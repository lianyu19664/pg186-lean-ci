import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsDFTQuad
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapScale
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertRadialMR

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set PrimeGap186PhysicalIntegralBounds

namespace PrimeGap186

section IBox2PolyBridge

/-- Exact lift from `IBox` (`iScale = 10^18`) to `IBox2` (`iScale2 = 10^20`). -/
def IBox2.ofIBox (b : IBox) : IBox2 :=
  ⟨b.lo * 100, b.hi * 100⟩

lemma IBox2.mem_ofIBox {x : ℝ} {b : IBox} (hb : b.mem x) :
    (IBox2.ofIBox b).mem x := by
  unfold IBox2.ofIBox IBox2.mem
  rcases hb with ⟨hlo, hhi⟩
  have hsc : (iScale2 : ℝ) = (iScale : ℝ) * (100 : ℝ) := by
    norm_num [iScale2, iScale]
  constructor
  · rw [show (((b.lo * 100 : ℤ) : ℝ) / (iScale2 : ℝ)) = (b.lo : ℝ) / (iScale : ℝ) by
      rw [hsc]; push_cast; ring]
    exact hlo
  · rw [show (((b.hi * 100 : ℤ) : ℝ) / (iScale2 : ℝ)) = (b.hi : ℝ) / (iScale : ℝ) by
      rw [hsc]; push_cast; ring]
    exact hhi

lemma polyMem_to_polyMem2 :
    ∀ {bs : List IBox} {cs : List ℝ},
      PolyMem bs cs → PolyMem2 (bs.map IBox2.ofIBox) cs
  | [], [], _ => trivial
  | b :: bs, c :: cs, ⟨hb, hrest⟩ => ⟨IBox2.mem_ofIBox hb, polyMem_to_polyMem2 hrest⟩

/-- Real polynomial addition (used for `radPolyMulReal`). -/
def radPolyAddReal : List ℝ → List ℝ → List ℝ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: radPolyAddReal xs ys

/-- `IBox2` polynomial addition. -/
def radPolyAdd2 : List IBox2 → List IBox2 → List IBox2
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x.add y :: radPolyAdd2 xs ys

lemma evalPoly_radPolyAddReal :
    ∀ (xs ys : List ℝ) (u : ℝ),
      evalPoly (radPolyAddReal xs ys) u = evalPoly xs u + evalPoly ys u
  | [], ys, u => by simp [radPolyAddReal, evalPoly]
  | x :: xs, [], u => by simp [radPolyAddReal, evalPoly]
  | x :: xs, y :: ys, u => by
      simp only [radPolyAddReal, evalPoly, evalPoly_radPolyAddReal xs ys u]
      ring

lemma mem_radPolyAdd2 :
    ∀ {xsB ysB : List IBox2} {xs ys : List ℝ},
      PolyMem2 xsB xs → PolyMem2 ysB ys → PolyMem2 (radPolyAdd2 xsB ysB) (radPolyAddReal xs ys)
  | [], ysB, [], ys, _, hy => hy
  | x :: xsB, [], c :: xs, [], hx, _ => hx
  | x :: xsB, y :: ysB, c :: xs, d :: ys, ⟨hx, hxs⟩, ⟨hy, hys⟩ =>
      ⟨IBox2.mem_add hx hy, mem_radPolyAdd2 hxs hys⟩

/-- Real polynomial multiplication. -/
def radPolyMulReal : List ℝ → List ℝ → List ℝ
  | [], _ => []
  | x :: xs, ys => radPolyAddReal (ys.map (x * ·)) (0 :: radPolyMulReal xs ys)

/-- `IBox2` polynomial multiplication. -/
def radPolyMul2 : List IBox2 → List IBox2 → List IBox2
  | [], _ => []
  | x :: xs, ys => radPolyAdd2 (ys.map (x.mulFast ·)) (IBox2.ofInt 0 :: radPolyMul2 xs ys)

lemma evalPoly_map_mul (c : ℝ) :
    ∀ (ys : List ℝ) (u : ℝ), evalPoly (ys.map (c * ·)) u = c * evalPoly ys u
  | [], u => by simp [evalPoly]
  | y :: ys, u => by
      simp only [List.map_cons, evalPoly, evalPoly_map_mul c ys u]
      ring

lemma evalPoly_radPolyMulReal :
    ∀ (xs ys : List ℝ) (u : ℝ),
      evalPoly (radPolyMulReal xs ys) u = evalPoly xs u * evalPoly ys u
  | [], ys, u => by simp [radPolyMulReal, evalPoly]
  | x :: xs, ys, u => by
      simp only [radPolyMulReal, evalPoly_radPolyAddReal, evalPoly_map_mul, evalPoly,
        evalPoly_radPolyMulReal xs ys u]
      ring

lemma polyMem2_map_mulFast {xB : IBox2} {x : ℝ} (hx : xB.mem x) :
    ∀ {ysB : List IBox2} {ys : List ℝ},
      PolyMem2 ysB ys → PolyMem2 (ysB.map (xB.mulFast ·)) (ys.map (x * ·))
  | [], [], _ => trivial
  | y :: ysB, d :: ys, ⟨hy, hys⟩ => ⟨IBox2.mem_mulFast hx hy, polyMem2_map_mulFast hx hys⟩

lemma mem_radPolyMul2 :
    ∀ {xsB ysB : List IBox2} {xs ys : List ℝ},
      PolyMem2 xsB xs → PolyMem2 ysB ys → PolyMem2 (radPolyMul2 xsB ysB) (radPolyMulReal xs ys)
  | [], _, [], _, _, _ => trivial
  | x :: xsB, ysB, c :: xs, ys, ⟨hx, hxs⟩, hy =>
      mem_radPolyAdd2 (polyMem2_map_mulFast hx hy) ⟨IBox2.mem_ofInt 0, mem_radPolyMul2 hxs hy⟩

/-- Dot product `∑ j, P[j] * S[j + k]` of an `IBox2` polynomial `P` with shifted power sums `S`. -/
def polyMomentAt2Aux : List IBox2 → List IBox2 → ℕ → IBox2
  | [], _, _ => IBox2.ofInt 0
  | c :: cs, S, idx => (c.mulFast (S.getD idx (IBox2.ofInt 0))).add (polyMomentAt2Aux cs S (idx + 1))

/-- Compute the `Nt` moments `m_k = ∑_{r ∈ Ico a b} P(u_r) * u_r^k` (`k = 0..Nt-1`) from
`P : List IBox2` and `S = powSumShifted2 ...`. -/
def polyMoments2 (P S : List IBox2) (Nt : ℕ) : List IBox2 :=
  (List.range Nt).map (fun k => polyMomentAt2Aux P S k)

lemma polyMoments2_length (P S : List IBox2) (Nt : ℕ) : (polyMoments2 P S Nt).length = Nt := by
  simp [polyMoments2]

private lemma mem_polyMomentAt2Aux {a b rc W : ℕ}
    {S : List IBox2}
    (hS : ∀ p (hp : p < S.length),
      (S[p]'hp).mem (∑ r ∈ Finset.Ico a b, (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ p)) :
    ∀ (P : List IBox2) (p : List ℝ) (k : ℕ),
      PolyMem2 P p → k + P.length ≤ S.length →
      (polyMomentAt2Aux P S k).mem
        (∑ r ∈ Finset.Ico a b, evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) *
          (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ k)
  | [], [], k, _, _ => by
      simp only [polyMomentAt2Aux, evalPoly, zero_mul, Finset.sum_const_zero]
      exact IBox2.mem_ofInt 0
  | cB :: csB, c :: cs, k, ⟨hc, hcs⟩, hlen => by
      simp only [polyMomentAt2Aux, List.length_cons] at hlen ⊢
      have hk_lt : k < S.length := by omega
      have hSk : (S.getD k (IBox2.ofInt 0)).mem
          (∑ r ∈ Finset.Ico a b, (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ k) := by
        rw [List.getD_eq_getElem _ _ hk_lt]
        exact hS k hk_lt
      have hterm := IBox2.mem_mulFast hc hSk
      have hrest := mem_polyMomentAt2Aux hS csB cs (k + 1) hcs (by omega)
      have hsum := IBox2.mem_add hterm hrest
      have heq : c * (∑ r ∈ Finset.Ico a b, (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ k) +
          (∑ r ∈ Finset.Ico a b, evalPoly cs (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) *
            (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ (k + 1)) =
          ∑ r ∈ Finset.Ico a b, evalPoly (c :: cs) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) *
            (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp only [evalPoly, pow_succ]
        ring
      rwa [heq] at hsum

lemma mem_polyMoments2 {a b rc W Nt : ℕ} {P S : List IBox2} {p : List ℝ}
    (hP : PolyMem2 P p) (hSlen : Nt + P.length ≤ S.length)
    (hS : ∀ q (hq : q < S.length),
      (S[q]'hq).mem (∑ r ∈ Finset.Ico a b, (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ q)) :
    ∀ k (hk : k < Nt),
      ((polyMoments2 P S Nt)[k]'(by rw [polyMoments2_length]; exact hk)).mem
        (∑ r ∈ Finset.Ico a b, evalPoly p (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) *
          (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ k) := by
  intro k hk
  simp only [polyMoments2, List.getElem_map, List.getElem_range]
  exact mem_polyMomentAt2Aux hS P p k hP (by omega)

end IBox2PolyBridge

section Inner2RadialBlocks

/-- Radial block specification covering a subinterval `[a, b)` of `[84931, 87234)`. -/
structure Inner2RadBlk where
  a : ℕ
  b : ℕ
  rc : ℕ
  W : ℕ
  sh0 : ℕ × ℕ × ℕ × ℕ
  sh1 : ℕ × ℕ × ℕ × ℕ
  sh2 : ℕ × ℕ × ℕ × ℕ

def inner2RadBlkDef : Inner2RadBlk :=
  ⟨84931, 84931, 84931, 1, (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)⟩

/-- Exact 13 radial blocks covering `[84931, 87234)` (union of `cap44781` and `cap35265` blocks). -/
def inner2RBlks : List Inner2RadBlk := [
  ⟨84931, 85094, 85012, 82, (0, 0, 1, 21), (1, 21, 1, 29), (1, 29, 1, 31)⟩,
  ⟨85094, 85162, 85128, 34, (0, 0, 1, 20), (1, 20, 1, 29), (1, 29, 1, 31)⟩,
  ⟨85162, 85471, 85316, 155, (0, 0, 1, 20), (1, 20, 1, 29), (1, 29, 1, 31)⟩,
  ⟨85471, 85552, 85511, 41, (0, 0, 1, 20), (1, 20, 1, 28), (1, 28, 1, 31)⟩,
  ⟨85552, 85666, 85609, 57, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 31)⟩,
  ⟨85666, 85964, 85815, 149, (0, 0, 1, 19), (1, 19, 1, 28), (1, 28, 1, 30)⟩,
  ⟨85964, 86335, 86149, 186, (0, 0, 1, 18), (1, 18, 1, 28), (1, 28, 1, 30)⟩,
  ⟨86335, 86526, 86430, 96, (0, 0, 1, 17), (1, 17, 1, 28), (1, 28, 1, 30)⟩,
  ⟨86526, 86670, 86598, 72, (0, 0, 1, 17), (1, 17, 1, 27), (1, 27, 1, 30)⟩,
  ⟨86670, 86965, 86817, 148, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 30)⟩,
  ⟨86965, 86971, 86968, 3, (0, 0, 1, 16), (1, 16, 1, 27), (1, 27, 1, 29)⟩,
  ⟨86971, 87195, 87083, 112, (0, 0, 1, 15), (1, 15, 1, 27), (1, 27, 1, 29)⟩,
  ⟨87195, 87234, 87214, 20, (0, 0, 1, 15), (1, 15, 1, 27), (1, 27, 1, 29)⟩
]

def inner2RadBlkMetaOk (blk : Inner2RadBlk) : Bool :=
  decide (blk.a ≤ blk.b) && decide (0 < blk.W) &&
  decide (blk.a ≤ blk.rc) && decide (blk.rc ≤ blk.b) &&
  decide (blk.rc ≤ blk.a + blk.W) && decide (blk.b ≤ blk.rc + blk.W + 1) &&
  checkMpRadialEval 0 blk.sh0.1 blk.sh0.2.1 0 blk.a blk.b &&
  checkMpRadialEval 0 blk.sh0.2.2.1 blk.sh0.2.2.2 89197 blk.a blk.b &&
  checkMpRadialEval 1 blk.sh1.1 blk.sh1.2.1 89197 blk.a blk.b &&
  checkMpRadialEval 1 blk.sh1.2.2.1 blk.sh1.2.2.2 95599 blk.a blk.b &&
  checkMpRadialEval 2 blk.sh2.1 blk.sh2.2.1 95599 blk.a blk.b &&
  checkMpRadialEval 2 blk.sh2.2.2.1 blk.sh2.2.2.2 98264 blk.a blk.b

lemma inner2RBlks_meta :
    inner2RBlks.length = 13 ∧
    (inner2RBlks.getD 0 inner2RadBlkDef).a = 84931 ∧
    (inner2RBlks.getD 12 inner2RadBlkDef).b = 87234 ∧
    (List.range 12).all (fun i =>
      decide ((inner2RBlks.getD i inner2RadBlkDef).b =
        (inner2RBlks.getD (i + 1) inner2RadBlkDef).a)) = true ∧
    inner2RBlks.all inner2RadBlkMetaOk = true := by
  decide +kernel

/-- Radial step `w * W` soundness for `w = σ_rad - i * (2 * π * m / (8 * K_oct))`. -/
lemma mem_radialWindowStepBox2_rad {K_oct m W : ℕ} (hK : 0 < K_oct)
    {sigmaNum sigmaDen : ℤ} (hden : 0 < sigmaDen) :
    (radialWindowStepBox2 K_oct m W sigmaNum sigmaDen).mem
      ((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) * (W : ℂ) -
        (((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (W : ℂ)) := by
  unfold radialWindowStepBox2
  constructor
  · have h1 := IBox2.mem_ofRat (sigmaNum * (W : ℤ)) hden
    have heq : (((sigmaNum * (W : ℤ) : ℤ) : ℝ) / (sigmaDen : ℝ)) =
        ((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) * (W : ℂ) -
          (((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (W : ℂ)).re := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im]
      push_cast; ring
    rwa [heq] at h1
  · have h8K : (0 : ℤ) < 8 * (K_oct : ℤ) := by omega
    have h1 := IBox2.mem_ofRat (-(2 * (m : ℤ) * (W : ℤ))) h8K
    have hmul := IBox2.mem_mulFast h1 IBox2.mem_pi
    have heq : ((-(2 * (m : ℤ) * (W : ℤ)) : ℤ) : ℝ) / ((8 * (K_oct : ℤ) : ℤ) : ℝ) * Real.pi =
        ((((sigmaNum : ℝ) / (sigmaDen : ℝ) : ℝ) : ℂ) * (W : ℂ) -
          (((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (W : ℂ)).im := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im]
      push_cast; ring
    rwa [heq] at hmul

/-- Upper bound `zNormBox` on `‖w * W‖` for `w = σ_rad - i * (2 * π * m / (8 * K_oct))`,
using `‖x + i y‖ ≤ |x| + |y|`. -/
def radStepNormHi2 (K_oct m W : ℕ) (sigRadNum sigRadDen : ℤ) : IBox2 :=
  let step := radialWindowStepBox2 K_oct m W sigRadNum sigRadDen
  let rAbs := max (Int.natAbs step.re.lo : ℤ) (Int.natAbs step.re.hi : ℤ)
  let iAbs := max (Int.natAbs step.im.lo : ℤ) (Int.natAbs step.im.hi : ℤ)
  ⟨0, rAbs + iAbs⟩

private lemma mem_radStepNormHi2_ge {K_oct m W : ℕ} (hK : 0 < K_oct)
    {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) :
    let w : ℂ := (((sigRadNum : ℝ) / (sigRadDen : ℝ) : ℝ) : ℂ) -
      (((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)
    ‖w * (W : ℂ)‖ ≤ ((radStepNormHi2 K_oct m W sigRadNum sigRadDen).hi : ℝ) / (iScale2 : ℝ) := by
  intro w
  have hstep := mem_radialWindowStepBox2_rad (m := m) (W := W) (sigmaNum := sigRadNum) hK hden
  have hmul_eq : w * (W : ℂ) =
      (((sigRadNum : ℝ) / (sigRadDen : ℝ) : ℝ) : ℂ) * (W : ℂ) -
        (((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (W : ℂ) := by
    simp only [w]; ring
  rw [hmul_eq]
  have hre : |(w * (W : ℂ)).re| ≤
      ((max (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.lo : ℤ)
            (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.hi : ℤ) : ℤ) : ℝ) /
        (iScale2 : ℝ) := by
    rw [hmul_eq]
    have h1 := hstep.1.1
    have h2 := hstep.1.2
    rw [abs_le]
    have hlo_le : -((max (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.lo : ℤ)
        (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.hi : ℤ) : ℤ) : ℝ) ≤
        ((radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.lo : ℝ) := by
      have : -(max (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.lo : ℤ)
          (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.hi : ℤ)) ≤
          (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.lo := by
        have := neg_abs_le (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.lo
        omega
      exact_mod_cast this
    have hhi_le : ((radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.hi : ℝ) ≤
        ((max (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.lo : ℤ)
            (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.hi : ℤ) : ℤ) : ℝ) := by
      have : (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.hi ≤
          max (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.lo : ℤ)
              (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.hi : ℤ) := by
        have := le_abs_self (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).re.hi
        omega
      exact_mod_cast this
    constructor
    · rw [← neg_div]; exact (div_le_div_of_nonneg_right hlo_le iScale2_pos.le).trans h1
    · exact h2.trans (div_le_div_of_nonneg_right hhi_le iScale2_pos.le)
  have him : |(w * (W : ℂ)).im| ≤
      ((max (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.lo : ℤ)
            (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.hi : ℤ) : ℤ) : ℝ) /
        (iScale2 : ℝ) := by
    rw [hmul_eq]
    have h1 := hstep.2.1
    have h2 := hstep.2.2
    rw [abs_le]
    have hlo_le : -((max (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.lo : ℤ)
        (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.hi : ℤ) : ℤ) : ℝ) ≤
        ((radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.lo : ℝ) := by
      have : -(max (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.lo : ℤ)
          (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.hi : ℤ)) ≤
          (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.lo := by
        have := neg_abs_le (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.lo
        omega
      exact_mod_cast this
    have hhi_le : ((radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.hi : ℝ) ≤
        ((max (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.lo : ℤ)
            (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.hi : ℤ) : ℤ) : ℝ) := by
      have : (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.hi ≤
          max (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.lo : ℤ)
              (Int.natAbs (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.hi : ℤ) := by
        have := le_abs_self (radialWindowStepBox2 K_oct m W sigRadNum sigRadDen).im.hi
        omega
      exact_mod_cast this
    constructor
    · rw [← neg_div]; exact (div_le_div_of_nonneg_right hlo_le iScale2_pos.le).trans h1
    · exact h2.trans (div_le_div_of_nonneg_right hhi_le iScale2_pos.le)
  have hnorm_le := Complex.norm_le_abs_re_add_abs_im (w * (W : ℂ))
  rw [← hmul_eq]
  calc ‖w * (W : ℂ)‖ ≤ |(w * (W : ℂ)).re| + |(w * (W : ℂ)).im| := hnorm_le
    _ ≤ _ := by
      have hadd := add_le_add hre him
      unfold radStepNormHi2
      dsimp only
      rw [Int.cast_add, add_div]
      exact hadd

/-- Computable `iScale2`-scaled error bound for `evalBlockFromBasis2` plus polynomial
approximation error on `[a, b)` for pair `(s₁, s₂)` at frequency `m`. -/
def radPairBlockErr2 (a b rc W K_oct m Nt : ℕ) (sigRadNum sigRadDen : ℤ)
    (e1 B1 e2 B2 : ℤ) : ℤ :=
  let len : ℤ := ((b - a : ℕ) : ℤ)
  let polyErrBox : IBox2 :=
    (IBox2.ofRat (len * (e1 * B2 + (B1 + e1) * e2)) 1000000000000000000000000000000000000).mulFast
      (IBox2.expSplit2 (sigRadNum * (b : ℤ)) sigRadDen)
  let zHi := radStepNormHi2 K_oct m W sigRadNum sigRadDen
  let expZHi := IBox2.expSplit2 zHi.hi iScale2
  let taylorFactor := ((zHi.pow Nt).divNat (Nat.factorial Nt)).mulFast expZHi
  let expRc := IBox2.expSplit2 (sigRadNum * (rc : ℤ)) sigRadDen
  let pBound := IBox2.ofRat (len * ((B1 + e1) * (B2 + e2))) 1000000000000000000000000000000000000
  let taylorErrBox := (expRc.mulFast pBound).mulFast taylorFactor
  max 0 polyErrBox.hi + max 0 taylorErrBox.hi

/-- Lookup `(s₁, s₂)` entry of an `11 × 11` matrix of `CBox2`s. -/
def cmatGet2 (G : List (List CBox2)) (s₁ s₂ : Fin 11) : CBox2 :=
  (G.getD s₁.1 []).getD s₂.1 (CBox2.ofIBox (IBox2.ofInt 0))

/-- Evaluate one radial block `blk` across all frequencies `(m, G_mat) ∈ freqG`,
computing `k012PolyBox` (`L = 10`) and `powSumShifted2` ONCE per block and using
`(s₁ ≤ s₂)` symmetry across the 66 unordered basis pairs. -/
def evalInner2RadBlockQuad2 (blk : Inner2RadBlk) (K_oct Nt : ℕ)
    (sigRadNum sigRadDen : ℤ) (freqG : List (ℕ × List (List CBox2))) : IBox2 :=
  let L_poly : ℕ := 10
  let r012 := k012PolyBoxMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2
    blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2
    blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2
    blk.a blk.b blk.rc blk.W L_poly
  let p2 : Fin 11 → List IBox2 := fun s => (r012.1 s).map IBox2.ofIBox
  let S := powSumShifted2 (Nt + 2 * L_poly - 2) (blk.b - blk.a) (blk.rc - blk.a) blk.W
  let momsMat : Fin 11 → Fin 11 → List IBox2 := fun s₁ s₂ =>
    polyMoments2 (radPolyMul2 (p2 s₁) (p2 s₂)) S Nt
  freqG.foldl (fun acc entry =>
    let m := entry.1
    let G := entry.2
    let expJc := CBox2.expPosConjRoot2 K_oct m blk.rc sigRadNum sigRadDen
    let basis := evalBasis2 (radialWindowStepBox2 K_oct m blk.W sigRadNum sigRadDen) Nt
    let mSum : IBox2 := (List.finRange 11).foldl (fun acc1 s₁ =>
      (List.finRange 11).foldl (fun acc2 s₂ =>
        if s₁.1 ≤ s₂.1 then
          let err := radPairBlockErr2 blk.a blk.b blk.rc blk.W K_oct m Nt sigRadNum sigRadDen
            (r012.2.1 s₁) (r012.2.2 s₁) (r012.2.1 s₂) (r012.2.2 s₂)
          let qBox := evalBlockFromBasis2 expJc (momsMat s₁ s₂) basis err
          let gBox := if s₁ = s₂ then cmatGet2 G s₁ s₂
                      else (cmatGet2 G s₁ s₂).add (cmatGet2 G s₂ s₁)
          acc2.add (qBox.mulFast gBox).re
        else acc2) acc1) (IBox2.ofInt 0)
    let wt : ℤ := if m = 0 then 1 else 2
    acc.add (mSum.mulFast (IBox2.ofInt wt))) (IBox2.ofInt 0)

/-- Soundness of `evalInner2RadBlockQuad2` on a single radial block `blk`. -/
theorem mem_evalInner2RadBlockQuad2 (blk : Inner2RadBlk)
    (hmeta : inner2RadBlkMetaOk blk = true)
    {K_oct Nt : ℕ} (hK : 0 < K_oct) (hNt : 1 ≤ Nt)
    {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    {freqG : List (ℕ × List (List CBox2))}
    {G_real : ℕ → Fin 11 → Fin 11 → ℂ}
    (hG : ∀ entry ∈ freqG, ∀ s₁ s₂ : Fin 11,
      (cmatGet2 entry.2 s₁ s₂).mem (G_real entry.1 s₁ s₂)) :
    (evalInner2RadBlockQuad2 blk K_oct Nt sigRadNum sigRadDen freqG).mem
      ((freqG.map (fun entry =>
        ((if entry.1 = 0 then (1 : ℝ) else 2) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Ico blk.a blk.b,
              (((trialKernel012 s₁ r / (10000000000 : ℝ)) *
                (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
                Complex.exp ((((sigRadNum : ℝ) / (sigRadDen : ℝ) : ℝ) : ℂ) * (r : ℂ)) *
                (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1) *
            G_real entry.1 s₁ s₂).re))).sum) := by
  -- Extract metadata facts from `hmeta`
  unfold inner2RadBlkMetaOk at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hW⟩, harc⟩, hrcb⟩, hrc1⟩, hrc2⟩, h0A⟩, h0B⟩, h1A⟩, h1B⟩, h2A⟩, h2B⟩
  have hdist : ∀ r ∈ Finset.Ico blk.a blk.b, |(r : ℝ) - (blk.rc : ℝ)| ≤ (blk.W : ℝ) :=
    dist_le_of_bounds hrc1 hrc2
  set L_poly : ℕ := 10
  have hkp := mem_k012PolyBoxMR (L := L_poly) hW (by decide) (by decide) hdist h0A h0B h1A h1B h2A h2B
  unfold evalInner2RadBlockQuad2
  dsimp only
  generalize k012PolyBoxMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2
    blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2
    blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2
    blk.a blk.b blk.rc blk.W 10 = r012 at hkp ⊢
  rcases hkp with ⟨p, hplen, hpmem, he_nn, hB_nn, happ, hKbd⟩
  set p2 : Fin 11 → List IBox2 := fun s => (r012.1 s).map IBox2.ofIBox
  set S := powSumShifted2 (Nt + 2 * L_poly - 2) (blk.b - blk.a) (blk.rc - blk.a) blk.W
  set σ : ℝ := (sigRadNum : ℝ) / (sigRadDen : ℝ)
  have hσ_nn : 0 ≤ σ := div_nonneg (by exact_mod_cast hsig_nn) (by exact_mod_cast hden.le)
  -- Shifted power-sum membership for `S`
  have hS_len : S.length = Nt + 2 * L_poly - 1 := by
    simp only [S, powSumShifted2_length]; omega
  have hS_mem : ∀ q (hq : q < S.length),
      (S[q]'hq).mem (∑ r ∈ Finset.Ico blk.a blk.b, (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ)) ^ q) := by
    intro q hq
    have hq' : q ≤ Nt + 2 * L_poly - 2 := by omega
    have hps := mem_powSumShifted2 (P := Nt + 2 * L_poly - 2) (L := blk.b - blk.a)
      (jc_rel := blk.rc - blk.a) hW q hq'
    have hsum_eq : ∑ j ∈ Finset.range (blk.b - blk.a),
        (((j : ℝ) - ((blk.rc - blk.a : ℕ) : ℝ)) / (blk.W : ℝ)) ^ q =
        ∑ r ∈ Finset.Ico blk.a blk.b, (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ)) ^ q := by
      refine Finset.sum_bij (fun j _ => blk.a + j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro j1 _ j2 _ h; omega
      · intro r hr; rw [Finset.mem_Ico] at hr
        exact ⟨r - blk.a, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        congr 2
        have hsub : ((blk.rc - blk.a : ℕ) : ℝ) = (blk.rc : ℝ) - (blk.a : ℝ) := by
          exact Nat.cast_sub harc
        rw [hsub]; push_cast; ring
    rw [hsum_eq] at hps
    exact hps
  -- Polynomial product length helper
  have hlen_add : ∀ xs ys : List IBox2, (radPolyAdd2 xs ys).length = max xs.length ys.length := by
    intro xs; induction xs with
    | nil => intro ys; simp [radPolyAdd2]
    | cons x xs ih =>
      intro ys; cases ys with
      | nil => simp [radPolyAdd2]
      | cons y ys => simp [radPolyAdd2, ih, Nat.succ_max_succ]
  have hlen_mul : ∀ xs ys : List IBox2, (radPolyMul2 xs ys).length ≤ xs.length + ys.length := by
    intro xs; induction xs with
    | nil => intro ys; simp [radPolyMul2]
    | cons x xs ih =>
      intro ys
      simp only [radPolyMul2, hlen_add, List.length_map, List.length_cons]
      have := ih ys
      omega
  -- Per-(m, s₁, s₂) enclosure of the block radial sum
  have hQ_mem : ∀ (m : ℕ) (s₁ s₂ : Fin 11),
      let expJc := CBox2.expPosConjRoot2 K_oct m blk.rc sigRadNum sigRadDen
      let basis := evalBasis2 (radialWindowStepBox2 K_oct m blk.W sigRadNum sigRadDen) Nt
      let err := radPairBlockErr2 blk.a blk.b blk.rc blk.W K_oct m Nt sigRadNum sigRadDen
        (r012.2.1 s₁) (r012.2.2 s₁) (r012.2.1 s₂) (r012.2.2 s₂)
      (evalBlockFromBasis2 expJc (polyMoments2 (radPolyMul2 (p2 s₁) (p2 s₂)) S Nt) basis err).mem
        (∑ r ∈ Finset.Ico blk.a blk.b,
          (((trialKernel012 s₁ r / (10000000000 : ℝ)) *
            (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * (r : ℂ)) *
            (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) := by
    intro m s₁ s₂
    dsimp only
    set w : ℂ := (σ : ℂ) - ((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I
    set expJc := CBox2.expPosConjRoot2 K_oct m blk.rc sigRadNum sigRadDen
    set basis := evalBasis2 (radialWindowStepBox2 K_oct m blk.W sigRadNum sigRadDen) Nt
    set P12 := radPolyMul2 (p2 s₁) (p2 s₂)
    set p12 := radPolyMulReal (p s₁) (p s₂)
    have hp2_1 : PolyMem2 (p2 s₁) (p s₁) := polyMem_to_polyMem2 (hpmem s₁)
    have hp2_2 : PolyMem2 (p2 s₂) (p s₂) := polyMem_to_polyMem2 (hpmem s₂)
    have hP12_mem : PolyMem2 P12 p12 := mem_radPolyMul2 hp2_1 hp2_2
    have hP12_len : P12.length ≤ 2 * L_poly := by
      have h1 := hlen_mul (p2 s₁) (p2 s₂)
      have hl1 : (p2 s₁).length = L_poly := by simp [p2, hplen s₁]
      have hl2 : (p2 s₂).length = L_poly := by simp [p2, hplen s₂]
      dsimp only [P12]
      omega
    -- Actually `radPolyMul2` of two length-L lists has length ≤ 2*L - 1
    have hP12_len' : Nt + P12.length ≤ S.length := by
      -- Since `L_poly = 10` and `p2 s` is nonempty, `radPolyMul2` has length ≤ 2*L_poly - 1
      have hlen_mul_exact : ∀ (xs ys : List IBox2), 1 ≤ ys.length →
          (radPolyMul2 xs ys).length ≤ xs.length + ys.length - 1 := by
        intro xs; induction xs with
        | nil => intro ys _; simp [radPolyMul2]
        | cons x xs ih =>
          intro ys hy
          simp only [radPolyMul2, hlen_add, List.length_map, List.length_cons]
          have := ih ys hy
          cases xs with
          | nil => simp [radPolyMul2]; omega
          | cons _ _ => simp only [List.length_cons] at this ⊢; omega
      have h1 := hlen_mul_exact (p2 s₁) (p2 s₂) (by simp [p2, hplen s₂, L_poly])
      have hl1 : (p2 s₁).length = L_poly := by simp [p2, hplen s₁]
      have hl2 : (p2 s₂).length = L_poly := by simp [p2, hplen s₂]
      dsimp only [P12]
      omega
    have hmoms_mem := mem_polyMoments2 hP12_mem hP12_len' hS_mem
    have hexp : expJc.mem (Complex.exp (w * (blk.rc : ℂ))) := by
      have h1 := CBox2.mem_expPosConjRoot2 (K := K_oct) (m := m) (jc := blk.rc) (sigmaNum := sigRadNum) hK hden
      have heq : (Complex.exp ((σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (-(m : ℤ))) ^ blk.rc =
          Complex.exp (w * (blk.rc : ℂ)) := by
        rw [mul_pow, ← Complex.exp_nat_mul, ← zpow_natCast, ← zpow_mul, rootOfUnity_zpow,
          ← Complex.exp_add]
        congr 1; simp only [w]; push_cast; ring
      rwa [heq] at h1
    have hbasis_mem : ∀ n (hn : n < Nt),
        (basis[n]'(by rw [evalBasis2_length]; exact hn)).mem
          ((w * (blk.W : ℂ)) ^ n / (Nat.factorial n : ℂ)) := by
      have hstep := mem_radialWindowStepBox2_rad (m := m) (W := blk.W) (sigmaNum := sigRadNum) hK hden
      have hmul_eq : w * (blk.W : ℂ) =
          (((sigRadNum : ℝ) / (sigRadDen : ℝ) : ℝ) : ℂ) * (blk.W : ℂ) -
            (((2 * Real.pi * (m : ℝ) / ((8 * K_oct : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (blk.W : ℂ) := by
        simp only [w]; ring
      rw [← hmul_eq] at hstep
      exact mem_evalBasis2 hstep Nt
    -- Split `radPairBlockErr2` into `polyErr` + `taylorErr`
    set e1 := r012.2.1 s₁
    set B1 := r012.2.2 s₁
    set e2 := r012.2.1 s₂
    set B2 := r012.2.2 s₂
    set len : ℤ := ((blk.b - blk.a : ℕ) : ℤ)
    set polyErrBox : IBox2 :=
      (IBox2.ofRat (len * (e1 * B2 + (B1 + e1) * e2)) 1000000000000000000000000000000000000).mulFast
        (IBox2.expSplit2 (sigRadNum * (blk.b : ℤ)) sigRadDen)
    set zHi := radStepNormHi2 K_oct m blk.W sigRadNum sigRadDen
    set expZHi := IBox2.expSplit2 zHi.hi iScale2
    set taylorFactor := ((zHi.pow Nt).divNat (Nat.factorial Nt)).mulFast expZHi
    set expRc := IBox2.expSplit2 (sigRadNum * (blk.rc : ℤ)) sigRadDen
    set pBound := IBox2.ofRat (len * ((B1 + e1) * (B2 + e2))) 1000000000000000000000000000000000000
    set taylorErrBox := (expRc.mulFast pBound).mulFast taylorFactor
    set polyErr : ℤ := max 0 polyErrBox.hi
    set taylorErr : ℤ := max 0 taylorErrBox.hi
    -- 1. Taylor bound for `g(r) = evalPoly p12 ((r - rc)/W)`
    have htaylor_bd :
        Real.exp (w.re * (blk.rc : ℝ)) *
          (∑ r ∈ Finset.Ico blk.a blk.b, |evalPoly p12 (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))|) *
          (‖w * (blk.W : ℂ)‖ ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp ‖w * (blk.W : ℂ)‖) ≤
          (taylorErr : ℝ) / (iScale2 : ℝ) := by
      have hwre : w.re = σ := by
        simp only [w, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
      rw [hwre]
      have hg_bd : ∀ r ∈ Finset.Ico blk.a blk.b,
          |evalPoly p12 (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))| ≤
            (((B1 + e1) * (B2 + e2) : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ) := by
        intro r hr
        rw [evalPoly_radPolyMulReal, abs_mul]
        have h1 : |evalPoly (p s₁) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))| ≤
            ((B1 + e1 : ℤ) : ℝ) / (iScale : ℝ) := by
          have ha1 := happ s₁ r hr
          have hk1 := hKbd s₁ r hr
          have htri : |evalPoly (p s₁) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))| ≤
              |trialKernel012 s₁ r / (10000000000 : ℝ)| +
                |trialKernel012 s₁ r / (10000000000 : ℝ) -
                  evalPoly (p s₁) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))| := by
            have := abs_sub_abs_le_abs_sub (evalPoly (p s₁) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ)))
              (trialKernel012 s₁ r / (10000000000 : ℝ))
            rw [abs_sub_comm] at this; linarith
          calc |evalPoly (p s₁) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))|
              ≤ |trialKernel012 s₁ r / (10000000000 : ℝ)| +
                |trialKernel012 s₁ r / (10000000000 : ℝ) -
                  evalPoly (p s₁) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))| := htri
            _ ≤ (B1 : ℝ) / (iScale : ℝ) + (e1 : ℝ) / (iScale : ℝ) := add_le_add hk1 ha1
            _ = ((B1 + e1 : ℤ) : ℝ) / (iScale : ℝ) := by push_cast; ring
        have h2 : |evalPoly (p s₂) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))| ≤
            ((B2 + e2 : ℤ) : ℝ) / (iScale : ℝ) := by
          have ha2 := happ s₂ r hr
          have hk2 := hKbd s₂ r hr
          have htri : |evalPoly (p s₂) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))| ≤
              |trialKernel012 s₂ r / (10000000000 : ℝ)| +
                |trialKernel012 s₂ r / (10000000000 : ℝ) -
                  evalPoly (p s₂) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))| := by
            have := abs_sub_abs_le_abs_sub (evalPoly (p s₂) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ)))
              (trialKernel012 s₂ r / (10000000000 : ℝ))
            rw [abs_sub_comm] at this; linarith
          calc |evalPoly (p s₂) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))|
              ≤ |trialKernel012 s₂ r / (10000000000 : ℝ)| +
                |trialKernel012 s₂ r / (10000000000 : ℝ) -
                  evalPoly (p s₂) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))| := htri
            _ ≤ (B2 : ℝ) / (iScale : ℝ) + (e2 : ℝ) / (iScale : ℝ) := add_le_add hk2 ha2
            _ = ((B2 + e2 : ℤ) : ℝ) / (iScale : ℝ) := by push_cast; ring
        have h12 := mul_le_mul h1 h2 (abs_nonneg _)
          (div_nonneg (by exact_mod_cast add_nonneg (hB_nn s₁) (he_nn s₁)) (by norm_num [iScale]))
        convert h12 using 1
        norm_num [iScale]; push_cast; ring
      have hsum_g : ∑ r ∈ Finset.Ico blk.a blk.b,
          |evalPoly p12 (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))| ≤
          ((len * ((B1 + e1) * (B2 + e2)) : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ) := by
        calc _ ≤ ∑ _r ∈ Finset.Ico blk.a blk.b,
              (((B1 + e1) * (B2 + e2) : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ) :=
            Finset.sum_le_sum hg_bd
          _ = ((blk.b - blk.a : ℕ) : ℝ) *
              ((((B1 + e1) * (B2 + e2) : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ = _ := by simp only [len]; push_cast; ring
      have hz_hi : ‖w * (blk.W : ℂ)‖ ≤ (zHi.hi : ℝ) / (iScale2 : ℝ) :=
        mem_radStepNormHi2_ge hK hden
      have hz_mem : zHi.mem ‖w * (blk.W : ℂ)‖ := by
        constructor
        · simp only [zHi, radStepNormHi2, Int.cast_zero, zero_div]; exact norm_nonneg _
        · exact hz_hi
      have hpow_mem : (zHi.pow Nt).mem (‖w * (blk.W : ℂ)‖ ^ Nt) := IBox2.mem_pow hz_mem Nt
      have hdiv_mem : ((zHi.pow Nt).divNat (Nat.factorial Nt)).mem
          (‖w * (blk.W : ℂ)‖ ^ Nt / (Nat.factorial Nt : ℝ)) :=
        IBox2.mem_divNat (Nat.factorial_pos Nt) hpow_mem
      have hexpZ_mem : expZHi.mem (Real.exp ((zHi.hi : ℝ) / (iScale2 : ℝ))) :=
        IBox2.mem_expSplit2 zHi.hi iScale2_int_pos
      have htf_mem : taylorFactor.mem
          ((‖w * (blk.W : ℂ)‖ ^ Nt / (Nat.factorial Nt : ℝ)) *
            Real.exp ((zHi.hi : ℝ) / (iScale2 : ℝ))) :=
        IBox2.mem_mulFast hdiv_mem hexpZ_mem
      have hexpRc_mem : expRc.mem (Real.exp (σ * (blk.rc : ℝ))) := by
        have h1 := IBox2.mem_expSplit2 (sigRadNum * (blk.rc : ℤ)) hden
        have heq : (((sigRadNum * (blk.rc : ℤ) : ℤ) : ℝ) / (sigRadDen : ℝ)) = σ * (blk.rc : ℝ) := by
          simp only [σ]; push_cast; ring
        rwa [heq] at h1
      have hpB_mem : pBound.mem
          (((len * ((B1 + e1) * (B2 + e2)) : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ)) :=
        IBox2.mem_ofRat _ (by norm_num)
      have hte_mem := IBox2.mem_mulFast (IBox2.mem_mulFast hexpRc_mem hpB_mem) htf_mem
      have hle1 : Real.exp (σ * (blk.rc : ℝ)) *
          (∑ r ∈ Finset.Ico blk.a blk.b, |evalPoly p12 (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))|) *
          (‖w * (blk.W : ℂ)‖ ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp ‖w * (blk.W : ℂ)‖) ≤
          Real.exp (σ * (blk.rc : ℝ)) *
            (((len * ((B1 + e1) * (B2 + e2)) : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ)) *
            (‖w * (blk.W : ℂ)‖ ^ Nt / (Nat.factorial Nt : ℝ) *
              Real.exp ((zHi.hi : ℝ) / (iScale2 : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hsum_g (Real.exp_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz_hi)
            (div_nonneg (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)))
          (mul_nonneg (div_nonneg (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)) (Real.exp_nonneg _))
          (mul_nonneg (Real.exp_nonneg _) (div_nonneg (by
            have hnn1 : 0 ≤ B1 + e1 := add_nonneg (hB_nn s₁) (he_nn s₁)
            have hnn2 : 0 ≤ B2 + e2 := add_nonneg (hB_nn s₂) (he_nn s₂)
            have hlen_nn : (0 : ℤ) ≤ len := Nat.cast_nonneg _
            exact_mod_cast mul_nonneg hlen_nn (mul_nonneg hnn1 hnn2)) (by norm_num)))
      exact hle1.trans (hte_mem.2.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast le_max_right (0 : ℤ) taylorErrBox.hi) iScale2_pos.le))
    -- 2. Apply `mem_evalBlockFromBasis2` with `taylorErr`
    have hblk_poly := mem_evalBlockFromBasis2 (a := blk.a) (b := blk.b) (jc := blk.rc) (W := blk.W)
      (Nt := Nt) hW hdist hexp (evalBasis2_length _ _) hbasis_mem
      (by rw [polyMoments2_length]) hmoms_mem htaylor_bd
    -- 3. Polynomial approximation error bound on `[a, b)`
    have hpoly_diff :
        ‖(∑ r ∈ Finset.Ico blk.a blk.b,
            (((trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((σ : ℂ) * (r : ℂ)) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) -
          (∑ r ∈ Finset.Ico blk.a blk.b,
            ((evalPoly p12 (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ)) : ℝ) : ℂ) *
              Complex.exp (w * (r : ℂ)))‖ ≤
          (polyErr : ℝ) / (iScale2 : ℝ) := by
      have hexp_eq : ∀ r : ℕ,
          Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m =
          Complex.exp (w * (r : ℂ)) := by
        intro r
        rw [← zpow_natCast, ← zpow_mul, rootOfUnity_zpow, ← Complex.exp_add]
        congr 1; simp only [w]; push_cast; ring
      have hsub_eq :
          (∑ r ∈ Finset.Ico blk.a blk.b,
            (((trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((σ : ℂ) * (r : ℂ)) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) -
          (∑ r ∈ Finset.Ico blk.a blk.b,
            ((evalPoly p12 (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ)) : ℝ) : ℂ) *
              Complex.exp (w * (r : ℂ))) =
          ∑ r ∈ Finset.Ico blk.a blk.b,
            ((((trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) -
              evalPoly p12 (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))) : ℝ) : ℂ) *
              Complex.exp (w * (r : ℂ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [mul_assoc, hexp_eq r, ← sub_mul, Complex.ofReal_sub]
      rw [hsub_eq]
      have hterm_bd : ∀ r ∈ Finset.Ico blk.a blk.b,
          ‖((((trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) -
              evalPoly p12 (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))) : ℝ) : ℂ) *
              Complex.exp (w * (r : ℂ))‖ ≤
            (((e1 * B2 + (B1 + e1) * e2 : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ)) *
              Real.exp (σ * (blk.b : ℝ)) := by
        intro r hr
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hwre : (w * (r : ℂ)).re = σ * (r : ℝ) := by
          simp only [w, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im]; ring
        rw [hwre]
        have hexp_le : Real.exp (σ * (r : ℝ)) ≤ Real.exp (σ * (blk.b : ℝ)) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hσ_nn)
          rw [Finset.mem_Ico] at hr
          exact_mod_cast hr.2.le
        have hdiff_le : |(trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) -
              evalPoly p12 (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))| ≤
            ((e1 * B2 + (B1 + e1) * e2 : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ) := by
          rw [evalPoly_radPolyMulReal]
          set k1 := trialKernel012 s₁ r / (10000000000 : ℝ)
          set k2 := trialKernel012 s₂ r / (10000000000 : ℝ)
          set q1 := evalPoly (p s₁) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))
          set q2 := evalPoly (p s₂) (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))
          have hsplit : k1 * k2 - q1 * q2 = (k1 - q1) * k2 + q1 * (k2 - q2) := by ring
          rw [hsplit]
          have hq1_le : |q1| ≤ ((B1 + e1 : ℤ) : ℝ) / (iScale : ℝ) := by
            have := abs_sub_abs_le_abs_sub q1 k1
            rw [abs_sub_comm] at this
            have ha1 := happ s₁ r hr
            have hk1 := hKbd s₁ r hr
            calc |q1| ≤ |k1| + |k1 - q1| := by linarith
              _ ≤ (B1 : ℝ) / (iScale : ℝ) + (e1 : ℝ) / (iScale : ℝ) := add_le_add hk1 ha1
              _ = ((B1 + e1 : ℤ) : ℝ) / (iScale : ℝ) := by push_cast; ring
          calc |(k1 - q1) * k2 + q1 * (k2 - q2)|
              ≤ |k1 - q1| * |k2| + |q1| * |k2 - q2| := by
                simpa [abs_mul] using abs_add_le ((k1 - q1) * k2) (q1 * (k2 - q2))
            _ ≤ ((e1 : ℝ) / (iScale : ℝ)) * ((B2 : ℝ) / (iScale : ℝ)) +
                (((B1 + e1 : ℤ) : ℝ) / (iScale : ℝ)) * ((e2 : ℝ) / (iScale : ℝ)) :=
              add_le_add
                (mul_le_mul (happ s₁ r hr) (hKbd s₂ r hr) (abs_nonneg _)
                  (div_nonneg (by exact_mod_cast he_nn s₁) (by norm_num [iScale])))
                (mul_le_mul hq1_le (happ s₂ r hr) (abs_nonneg _)
                  (div_nonneg (by exact_mod_cast add_nonneg (hB_nn s₁) (he_nn s₁)) (by norm_num [iScale])))
            _ = ((e1 * B2 + (B1 + e1) * e2 : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ) := by
              norm_num [iScale]; push_cast; ring
        exact mul_le_mul hdiff_le hexp_le (Real.exp_nonneg _)
          (div_nonneg (by
            have : 0 ≤ e1 * B2 + (B1 + e1) * e2 :=
              add_nonneg (mul_nonneg (he_nn s₁) (hB_nn s₂))
                (mul_nonneg (add_nonneg (hB_nn s₁) (he_nn s₁)) (he_nn s₂))
            exact_mod_cast this) (by norm_num))
      have hpe_mem : polyErrBox.mem
          ((((len * (e1 * B2 + (B1 + e1) * e2) : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ)) *
            Real.exp (σ * (blk.b : ℝ))) := by
        have h1 := IBox2.mem_ofRat (len * (e1 * B2 + (B1 + e1) * e2)) (by norm_num : (0 : ℤ) < 1000000000000000000000000000000000000)
        have h2 := IBox2.mem_expSplit2 (sigRadNum * (blk.b : ℤ)) hden
        have heq : (((sigRadNum * (blk.b : ℤ) : ℤ) : ℝ) / (sigRadDen : ℝ)) = σ * (blk.b : ℝ) := by
          simp only [σ]; push_cast; ring
        rw [heq] at h2
        exact IBox2.mem_mulFast h1 h2
      calc _ ≤ ∑ r ∈ Finset.Ico blk.a blk.b,
            ‖((((trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) -
              evalPoly p12 (((r : ℝ) - (blk.rc : ℝ)) / (blk.W : ℝ))) : ℝ) : ℂ) *
              Complex.exp (w * (r : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.Ico blk.a blk.b,
            (((e1 * B2 + (B1 + e1) * e2 : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ)) *
              Real.exp (σ * (blk.b : ℝ)) := Finset.sum_le_sum hterm_bd
        _ = (((len * (e1 * B2 + (B1 + e1) * e2) : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ)) *
              Real.exp (σ * (blk.b : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; simp only [len]; push_cast; ring
        _ ≤ (polyErrBox.hi : ℝ) / (iScale2 : ℝ) := hpe_mem.2
        _ ≤ (polyErr : ℝ) / (iScale2 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0 : ℤ) polyErrBox.hi) iScale2_pos.le
    -- 4. Combine `hblk_poly` (widened by `taylorErr`) with `hpoly_diff` (widened by `polyErr`)
    have hwid := CBox2.mem_widen hblk_poly hpoly_diff
    -- `((base).widen taylorErr).widen polyErr = base.widen (polyErr + taylorErr)`
    have hEqBox :
        (evalBlockFromBasis2 expJc (polyMoments2 P12 S Nt) basis taylorErr).widen polyErr =
        evalBlockFromBasis2 expJc (polyMoments2 P12 S Nt) basis
          (radPairBlockErr2 blk.a blk.b blk.rc blk.W K_oct m Nt sigRadNum sigRadDen e1 B1 e2 B2) := by
      unfold evalBlockFromBasis2 CBox2.widen IBox2.widen radPairBlockErr2
      dsimp only
      simp only [CBox2.mk.injEq, IBox2.mk.injEq]
      exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
    rwa [hEqBox] at hwid
  -- Fold over `freqG` and `(s₁, s₂)` using symmetry `Q(s₁, s₂) = Q(s₂, s₁)`
  -- General foldl membership over `freqG`
  have hfold : ∀ (entries : List (ℕ × List (List CBox2))) (initB : IBox2) (initR : ℝ),
      initB.mem initR →
      (∀ entry ∈ entries, ∀ s₁ s₂ : Fin 11, (cmatGet2 entry.2 s₁ s₂).mem (G_real entry.1 s₁ s₂)) →
      (entries.foldl (fun acc entry =>
        let m := entry.1
        let G := entry.2
        let expJc := CBox2.expPosConjRoot2 K_oct m blk.rc sigRadNum sigRadDen
        let basis := evalBasis2 (radialWindowStepBox2 K_oct m blk.W sigRadNum sigRadDen) Nt
        let mSum : IBox2 := (List.finRange 11).foldl (fun acc1 s₁ =>
          (List.finRange 11).foldl (fun acc2 s₂ =>
            if s₁.1 ≤ s₂.1 then
              let err := radPairBlockErr2 blk.a blk.b blk.rc blk.W K_oct m Nt sigRadNum sigRadDen
                (r012.2.1 s₁) (r012.2.2 s₁) (r012.2.1 s₂) (r012.2.2 s₂)
              let qBox := evalBlockFromBasis2 expJc (polyMoments2 (radPolyMul2 (p2 s₁) (p2 s₂)) S Nt) basis err
              let gBox := if s₁ = s₂ then cmatGet2 G s₁ s₂
                          else (cmatGet2 G s₁ s₂).add (cmatGet2 G s₂ s₁)
              acc2.add (qBox.mulFast gBox).re
            else acc2) acc1) (IBox2.ofInt 0)
        let wt : ℤ := if m = 0 then 1 else 2
        acc.add (mSum.mulFast (IBox2.ofInt wt))) initB).mem
      (initR + (entries.map (fun entry =>
        (if entry.1 = 0 then (1 : ℝ) else 2) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Ico blk.a blk.b,
              (((trialKernel012 s₁ r / (10000000000 : ℝ)) *
                (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
                Complex.exp ((σ : ℂ) * (r : ℂ)) *
                (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1) *
            G_real entry.1 s₁ s₂).re)).sum) := by
    intro entries
    induction entries with
    | nil =>
        intro initB initR hinit _
        simpa using hinit
    | cons entry rest ih =>
        intro initB initR hinit hGe
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hGe_hd : ∀ s₁ s₂ : Fin 11, (cmatGet2 entry.2 s₁ s₂).mem (G_real entry.1 s₁ s₂) :=
          hGe entry (List.mem_cons_self)
        -- Prove inner double foldl encloses the `11 × 11` real-part sum
        set Q : Fin 11 → Fin 11 → ℂ := fun s₁ s₂ =>
          ∑ r ∈ Finset.Ico blk.a blk.b,
            (((trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((σ : ℂ) * (r : ℂ)) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1
        have hQ_symm : ∀ s₁ s₂ : Fin 11, Q s₁ s₂ = Q s₂ s₁ := by
          intro s₁ s₂
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [mul_comm (trialKernel012 s₁ r / (10000000000 : ℝ))]
        have hinner_fold :
            ((List.finRange 11).foldl (fun acc1 s₁ =>
              (List.finRange 11).foldl (fun acc2 s₂ =>
                if s₁.1 ≤ s₂.1 then
                  let err := radPairBlockErr2 blk.a blk.b blk.rc blk.W K_oct entry.1 Nt sigRadNum sigRadDen
                    (r012.2.1 s₁) (r012.2.2 s₁) (r012.2.1 s₂) (r012.2.2 s₂)
                  let qBox := evalBlockFromBasis2
                    (CBox2.expPosConjRoot2 K_oct entry.1 blk.rc sigRadNum sigRadDen)
                    (polyMoments2 (radPolyMul2 (p2 s₁) (p2 s₂)) S Nt)
                    (evalBasis2 (radialWindowStepBox2 K_oct entry.1 blk.W sigRadNum sigRadDen) Nt) err
                  let gBox := if s₁ = s₂ then cmatGet2 entry.2 s₁ s₂
                              else (cmatGet2 entry.2 s₁ s₂).add (cmatGet2 entry.2 s₂ s₁)
                  acc2.add (qBox.mulFast gBox).re
                else acc2) acc1) (IBox2.ofInt 0)).mem
            (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (Q s₁ s₂ * G_real entry.1 s₁ s₂).re) := by
          -- Step-by-step induction on lists for inner foldl
          have hpair_mem : ∀ (xs : List (Fin 11)) (ys : List (Fin 11)) (aB : IBox2) (aR : ℝ),
              aB.mem aR →
              (xs.foldl (fun acc1 s₁ =>
                ys.foldl (fun acc2 s₂ =>
                  if s₁.1 ≤ s₂.1 then
                    let err := radPairBlockErr2 blk.a blk.b blk.rc blk.W K_oct entry.1 Nt sigRadNum sigRadDen
                      (r012.2.1 s₁) (r012.2.2 s₁) (r012.2.1 s₂) (r012.2.2 s₂)
                    let qBox := evalBlockFromBasis2
                      (CBox2.expPosConjRoot2 K_oct entry.1 blk.rc sigRadNum sigRadDen)
                      (polyMoments2 (radPolyMul2 (p2 s₁) (p2 s₂)) S Nt)
                      (evalBasis2 (radialWindowStepBox2 K_oct entry.1 blk.W sigRadNum sigRadDen) Nt) err
                    let gBox := if s₁ = s₂ then cmatGet2 entry.2 s₁ s₂
                                else (cmatGet2 entry.2 s₁ s₂).add (cmatGet2 entry.2 s₂ s₁)
                    acc2.add (qBox.mulFast gBox).re
                  else acc2) acc1) aB).mem
              (aR + (xs.map (fun s₁ => (ys.map (fun s₂ =>
                if s₁.1 ≤ s₂.1 then
                  (Q s₁ s₂ * (if s₁ = s₂ then G_real entry.1 s₁ s₂
                              else G_real entry.1 s₁ s₂ + G_real entry.1 s₂ s₁)).re
                else 0)).sum)).sum) := by
            intro xs
            induction xs with
            | nil => intro ys aB aR ha; simpa using ha
            | cons s₁ xs' ihx =>
              intro ys aB aR ha
              simp only [List.foldl_cons, List.map_cons, List.sum_cons]
              have hrow : ∀ (zs : List (Fin 11)) (bB : IBox2) (bR : ℝ),
                  bB.mem bR →
                  (zs.foldl (fun acc2 s₂ =>
                    if s₁.1 ≤ s₂.1 then
                      let err := radPairBlockErr2 blk.a blk.b blk.rc blk.W K_oct entry.1 Nt sigRadNum sigRadDen
                        (r012.2.1 s₁) (r012.2.2 s₁) (r012.2.1 s₂) (r012.2.2 s₂)
                      let qBox := evalBlockFromBasis2
                        (CBox2.expPosConjRoot2 K_oct entry.1 blk.rc sigRadNum sigRadDen)
                        (polyMoments2 (radPolyMul2 (p2 s₁) (p2 s₂)) S Nt)
                        (evalBasis2 (radialWindowStepBox2 K_oct entry.1 blk.W sigRadNum sigRadDen) Nt) err
                      let gBox := if s₁ = s₂ then cmatGet2 entry.2 s₁ s₂
                                  else (cmatGet2 entry.2 s₁ s₂).add (cmatGet2 entry.2 s₂ s₁)
                      acc2.add (qBox.mulFast gBox).re
                    else acc2) bB).mem
                  (bR + (zs.map (fun s₂ =>
                    if s₁.1 ≤ s₂.1 then
                      (Q s₁ s₂ * (if s₁ = s₂ then G_real entry.1 s₁ s₂
                                  else G_real entry.1 s₁ s₂ + G_real entry.1 s₂ s₁)).re
                    else 0)).sum) := by
                intro zs
                induction zs with
                | nil => intro bB bR hb; simpa using hb
                | cons s₂ zs' ihz =>
                  intro bB bR hb
                  simp only [List.foldl_cons, List.map_cons, List.sum_cons]
                  split_ifs with hle hEq
                  · have hq := hQ_mem entry.1 s₁ s₂
                    have hg := hGe_hd s₁ s₂
                    have hmul := CBox2.mem_mulFast hq hg
                    have h1 := ihz _ _ (IBox2.mem_add hb hmul.1)
                    simpa only [add_assoc] using h1
                  · have hq := hQ_mem entry.1 s₁ s₂
                    have hg := CBox2.mem_add (hGe_hd s₁ s₂) (hGe_hd s₂ s₁)
                    have hmul := CBox2.mem_mulFast hq hg
                    have h1 := ihz _ _ (IBox2.mem_add hb hmul.1)
                    simpa only [add_assoc] using h1
                  · have h1 := ihz _ _ hb
                    simpa only [zero_add] using h1
              have hstep := ihx ys _ _ (hrow ys aB aR ha)
              simpa only [add_assoc] using hstep
          have hfin := hpair_mem (List.finRange 11) (List.finRange 11) (IBox2.ofInt 0) 0 (IBox2.mem_ofInt 0)
          have hsum_eq :
              (0 : ℝ) + ((List.finRange 11).map (fun s₁ => ((List.finRange 11).map (fun s₂ =>
                if s₁.1 ≤ s₂.1 then
                  (Q s₁ s₂ * (if s₁ = s₂ then G_real entry.1 s₁ s₂
                              else G_real entry.1 s₁ s₂ + G_real entry.1 s₂ s₁)).re
                else 0)).sum)).sum =
              ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (Q s₁ s₂ * G_real entry.1 s₁ s₂).re := by
            rw [zero_add]
            have hlist_eq : ∀ f : Fin 11 → ℝ, ((List.finRange 11).map f).sum = ∑ s : Fin 11, f s := by
              intro f; rw [Fin.sum_univ_def]
            simp only [hlist_eq]
            -- Split RHS into `s₁ ≤ s₂` and `s₂ < s₁`, then swap indices on `s₂ < s₁`
            have hsplit_term : ∀ s₁ s₂ : Fin 11,
                (if s₁.1 ≤ s₂.1 then
                  (Q s₁ s₂ * (if s₁ = s₂ then G_real entry.1 s₁ s₂
                              else G_real entry.1 s₁ s₂ + G_real entry.1 s₂ s₁)).re
                else 0) =
                (if s₁.1 ≤ s₂.1 then (Q s₁ s₂ * G_real entry.1 s₁ s₂).re else 0) +
                (if s₁.1 < s₂.1 then (Q s₂ s₁ * G_real entry.1 s₂ s₁).re else 0) := by
              intro s₁ s₂
              by_cases hlt : s₁.1 < s₂.1
              · have hle : s₁.1 ≤ s₂.1 := hlt.le
                have hne : s₁ ≠ s₂ := fun h => by subst h; omega
                simp only [hle, hne, hlt, ↓reduceIte, mul_add, Complex.add_re, hQ_symm s₁ s₂]
              · by_cases heq : s₁ = s₂
                · subst heq; simp
                · have hle : ¬ s₁.1 ≤ s₂.1 := fun h => hlt (lt_of_le_of_ne h (fun h' => heq (Fin.ext h')))
                  simp [hle, hlt]
            simp_rw [hsplit_term, Finset.sum_add_distrib]
            have hswap : ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
                (if s₁.1 < s₂.1 then (Q s₂ s₁ * G_real entry.1 s₂ s₁).re else 0) =
                ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
                (if s₂.1 < s₁.1 then (Q s₁ s₂ * G_real entry.1 s₁ s₂).re else 0) := by
              rw [Finset.sum_comm]
            rw [hswap, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun s₁ _ => ?_)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun s₂ _ => ?_)
            by_cases hle : s₁.1 ≤ s₂.1
            · have hnot : ¬ s₂.1 < s₁.1 := by omega
              simp [hle, hnot]
            · have hgt : s₂.1 < s₁.1 := by omega
              simp [hle, hgt]
          rwa [hsum_eq] at hfin
        have hwt_mem : (IBox2.ofInt (if entry.1 = 0 then 1 else 2)).mem
            (if entry.1 = 0 then (1 : ℝ) else 2) := by
          split_ifs
          · simpa [Int.cast_one] using IBox2.mem_ofInt 1
          · simpa [Int.cast_ofNat] using IBox2.mem_ofInt 2
        have hprod := IBox2.mem_mulFast hinner_fold hwt_mem
        have hstep := ih _ _ (IBox2.mem_add hinit hprod)
          (fun e he => hGe e (List.mem_cons_of_mem _ he))
        have hcomm : initR + (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (Q s₁ s₂ * G_real entry.1 s₁ s₂).re) *
            (if entry.1 = 0 then (1 : ℝ) else 2) =
            initR + (if entry.1 = 0 then (1 : ℝ) else 2) *
              (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (Q s₁ s₂ * G_real entry.1 s₁ s₂).re) := by ring
        rw [hcomm] at hstep
        simpa only [add_assoc, Complex.re_sum] using hstep
  have h0 := hfold freqG (IBox2.ofInt 0) 0 (IBox2.mem_ofInt 0) hG
  simpa only [zero_add, Complex.re_sum] using h0

/-- Compute the `11 × 11` `L¹` radial norm matrix across all 13 blocks of `[84931, 87234)`:
`mat[s₁][s₂]` upper-bounds `∑ r ∈ [84931, 87233], |K_{s₁}(r) * K_{s₂}(r)| * exp(σ_rad * r)`. -/
def inner2RadBlkL1Mat (blk : Inner2RadBlk) (sigRadNum sigRadDen : ℤ) : List (List IBox2) :=
  let r012 := k012PolyBoxMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2
    blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2
    blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2
    blk.a blk.b blk.rc blk.W 10
  let len : ℤ := ((blk.b - blk.a : ℕ) : ℤ)
  let expB := IBox2.expSplit2 (sigRadNum * (blk.b : ℤ)) sigRadDen
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      (IBox2.ofRat (len * (r012.2.2 s₁ * r012.2.2 s₂)) 1000000000000000000000000000000000000).mulFast expB

def inner2RadL1MatAdd (A B : List (List IBox2)) : List (List IBox2) :=
  (List.finRange 11).map fun s₁ =>
    (List.finRange 11).map fun s₂ =>
      ((A.getD s₁.1 []).getD s₂.1 (IBox2.ofInt 0)).add
        ((B.getD s₁.1 []).getD s₂.1 (IBox2.ofInt 0))

def inner2RadL1Mat (sigRadNum sigRadDen : ℤ) : List (List IBox2) :=
  inner2RBlks.foldl (fun acc blk => inner2RadL1MatAdd acc (inner2RadBlkL1Mat blk sigRadNum sigRadDen)) []

def imatGet2 (A : List (List IBox2)) (s₁ s₂ : Fin 11) : IBox2 :=
  (A.getD s₁.1 []).getD s₂.1 (IBox2.ofInt 0)

lemma inner2RadL1Mat_sound {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (s₁ s₂ : Fin 11) :
    ∑ r ∈ Finset.Icc 84931 87233,
      |trialKernel012 s₁ r / (10000000000 : ℝ)| * |trialKernel012 s₂ r / (10000000000 : ℝ)| *
        Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) ≤
      ((imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).hi : ℝ) / (iScale2 : ℝ) := by
  have hmeta := inner2RBlks_meta
  have hIcc : Finset.Icc 84931 87233 = Finset.Ico 84931 87234 := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  set σ : ℝ := (sigRadNum : ℝ) / (sigRadDen : ℝ)
  have hσ_nn : 0 ≤ σ := div_nonneg (by exact_mod_cast hsig_nn) (by exact_mod_cast hden.le)
  -- Per-block bound
  have hblk_bd : ∀ blk ∈ inner2RBlks,
      ∑ r ∈ Finset.Ico blk.a blk.b,
        |trialKernel012 s₁ r / (10000000000 : ℝ)| * |trialKernel012 s₂ r / (10000000000 : ℝ)| *
          Real.exp (σ * (r : ℝ)) ≤
        ((imatGet2 (inner2RadBlkL1Mat blk sigRadNum sigRadDen) s₁ s₂).hi : ℝ) / (iScale2 : ℝ) := by
    intro blk hblk
    have hm := List.all_eq_true.mp hmeta.2.2.2.2 blk hblk
    unfold inner2RadBlkMetaOk at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hW⟩, _⟩, _⟩, hrc1⟩, hrc2⟩, h0A⟩, h0B⟩, h1A⟩, h1B⟩, h2A⟩, h2B⟩
    rcases mem_k012PolyBoxMR (L := 10) hW (by decide) (by decide) (dist_le_of_bounds hrc1 hrc2) h0A h0B h1A h1B h2A h2B with
      ⟨_, _, _, _, hB_nn, _, hKbd⟩
    set r012 := k012PolyBoxMR blk.sh0.1 blk.sh0.2.1 blk.sh0.2.2.1 blk.sh0.2.2.2
      blk.sh1.1 blk.sh1.2.1 blk.sh1.2.2.1 blk.sh1.2.2.2
      blk.sh2.1 blk.sh2.2.1 blk.sh2.2.2.1 blk.sh2.2.2.2
      blk.a blk.b blk.rc blk.W 10
    set len : ℤ := ((blk.b - blk.a : ℕ) : ℤ)
    have hmem : (imatGet2 (inner2RadBlkL1Mat blk sigRadNum sigRadDen) s₁ s₂).mem
        ((((len * (r012.2.2 s₁ * r012.2.2 s₂) : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ)) *
          Real.exp (σ * (blk.b : ℝ))) := by
      unfold imatGet2 inner2RadBlkL1Mat
      dsimp only
      simp only [List.getD_eq_getElem, List.length_map, List.length_finRange, Fin.is_lt,
        List.getElem_map, List.getElem_finRange]
      have h1 := IBox2.mem_ofRat (len * (r012.2.2 s₁ * r012.2.2 s₂)) (by norm_num : (0 : ℤ) < 1000000000000000000000000000000000000)
      have h2 := IBox2.mem_expSplit2 (sigRadNum * (blk.b : ℤ)) hden
      have heq : (((sigRadNum * (blk.b : ℤ) : ℤ) : ℝ) / (sigRadDen : ℝ)) = σ * (blk.b : ℝ) := by
        simp only [σ]; push_cast; ring
      rw [heq] at h2
      exact IBox2.mem_mulFast h1 h2
    calc _ ≤ ∑ _r ∈ Finset.Ico blk.a blk.b,
          (((r012.2.2 s₁ * r012.2.2 s₂ : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ)) *
            Real.exp (σ * (blk.b : ℝ)) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          have hk1 := hKbd s₁ r hr
          have hk2 := hKbd s₂ r hr
          have h12 := mul_le_mul hk1 hk2 (abs_nonneg _)
            (div_nonneg (by exact_mod_cast hB_nn s₁) (by norm_num [iScale]))
          have h12' : |trialKernel012 s₁ r / (10000000000 : ℝ)| *
              |trialKernel012 s₂ r / (10000000000 : ℝ)| ≤
              ((r012.2.2 s₁ * r012.2.2 s₂ : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ) := by
            convert h12 using 1; norm_num [iScale]; push_cast; ring
          have hexp : Real.exp (σ * (r : ℝ)) ≤ Real.exp (σ * (blk.b : ℝ)) := by
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hσ_nn)
            rw [Finset.mem_Ico] at hr; exact_mod_cast hr.2.le
          exact mul_le_mul h12' hexp (Real.exp_nonneg _)
            (div_nonneg (by exact_mod_cast mul_nonneg (hB_nn s₁) (hB_nn s₂)) (by norm_num))
      _ = ((((len * (r012.2.2 s₁ * r012.2.2 s₂) : ℤ) : ℝ) / (1000000000000000000000000000000000000 : ℝ)) *
            Real.exp (σ * (blk.b : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; simp only [len]; push_cast; ring
      _ ≤ _ := hmem.2
  -- Partition `[84931, 87234)` into the 13 blocks
  have hsum_part : ∑ r ∈ Finset.Ico 84931 87234,
      |trialKernel012 s₁ r / (10000000000 : ℝ)| * |trialKernel012 s₂ r / (10000000000 : ℝ)| *
        Real.exp (σ * (r : ℝ)) =
      (inner2RBlks.map (fun blk =>
        ∑ r ∈ Finset.Ico blk.a blk.b,
          |trialKernel012 s₁ r / (10000000000 : ℝ)| * |trialKernel012 s₂ r / (10000000000 : ℝ)| *
            Real.exp (σ * (r : ℝ)))).sum := by
    have h := sum_Ico_of_blocks
      (g := fun r => |trialKernel012 s₁ r / (10000000000 : ℝ)| *
        |trialKernel012 s₂ r / (10000000000 : ℝ)| * Real.exp (σ * (r : ℝ)))
      (A0 := 84931) (B0 := 87234) (inner2RBlks.map (fun blk => (blk.a, blk.b)))
      (by decide) (by decide) (by decide) (by decide)
      (by
        intro i hi
        have hi' : i < 12 := by simp only [List.length_map, hmeta.1] at hi; omega
        interval_cases i <;> decide)
    rw [← h, List.map_map]; exact congrArg List.sum (List.map_congr_left (fun _ _ => rfl))
  rw [hsum_part]
  -- Foldl `.hi` sum identity
  have himat_add : ∀ A B : List (List IBox2),
      (imatGet2 (inner2RadL1MatAdd A B) s₁ s₂).hi =
      (imatGet2 A s₁ s₂).hi + (imatGet2 B s₁ s₂).hi := by
    intro A B
    unfold imatGet2 inner2RadL1MatAdd
    simp only [List.getD_eq_getElem, List.length_map, List.length_finRange, Fin.is_lt,
      List.getElem_map, List.getElem_finRange]
    rfl
  have hfold_hi : ∀ (xs : List Inner2RadBlk) (init : List (List IBox2)),
      (imatGet2 (xs.foldl (fun acc blk =>
        inner2RadL1MatAdd acc (inner2RadBlkL1Mat blk sigRadNum sigRadDen)) init) s₁ s₂).hi =
      (imatGet2 init s₁ s₂).hi +
        (xs.map (fun blk => (imatGet2 (inner2RadBlkL1Mat blk sigRadNum sigRadDen) s₁ s₂).hi)).sum := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons b bs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, himat_add]
      ring
  have hhi_eq : (imatGet2 (inner2RadL1Mat sigRadNum sigRadDen) s₁ s₂).hi =
      (inner2RBlks.map (fun blk => (imatGet2 (inner2RadBlkL1Mat blk sigRadNum sigRadDen) s₁ s₂).hi)).sum := by
    have h := hfold_hi inner2RBlks []
    have h0 : (imatGet2 [] s₁ s₂).hi = 0 := by simp [imatGet2, IBox2.ofInt]
    rw [h0, zero_add] at h
    exact h
  rw [hhi_eq]
  have hlist_le : ∀ (xs : List Inner2RadBlk),
      (∀ blk ∈ xs,
        ∑ r ∈ Finset.Ico blk.a blk.b,
          |trialKernel012 s₁ r / (10000000000 : ℝ)| * |trialKernel012 s₂ r / (10000000000 : ℝ)| *
            Real.exp (σ * (r : ℝ)) ≤
          ((imatGet2 (inner2RadBlkL1Mat blk sigRadNum sigRadDen) s₁ s₂).hi : ℝ) / (iScale2 : ℝ)) →
      (xs.map (fun blk =>
        ∑ r ∈ Finset.Ico blk.a blk.b,
          |trialKernel012 s₁ r / (10000000000 : ℝ)| * |trialKernel012 s₂ r / (10000000000 : ℝ)| *
            Real.exp (σ * (r : ℝ)))).sum ≤
      ((xs.map (fun blk => (imatGet2 (inner2RadBlkL1Mat blk sigRadNum sigRadDen) s₁ s₂).hi)).sum : ℝ) /
        (iScale2 : ℝ) := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons b bs ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
      exact add_le_add (hall b (List.mem_cons_self))
        (ih (fun blk hblk => hall blk (List.mem_cons_of_mem _ hblk)))
  exact hlist_le inner2RBlks hblk_bd

/-- Block-swapped zero-aliasing `11 × 11` quadratic DFT upper-bound theorem on `[84931, 87233]`:
evaluates `k012PolyBox` ONCE per radial block (13 blocks total) instead of per frequency,
combining `dft_quad_sum_upper_le`, `dft_quad_conj_symm`, and `mem_evalInner2RadBlockQuad2`. -/
theorem inner2_quad_dft_of_blocks {K_oct K_freq Nt D target : ℕ}
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct)
    (h87233_M : 87233 < 8 * K_oct) (h87233_D : 87233 < D) (hNt : 1 ≤ Nt)
    (σ : ℝ) (R_wt : ℕ → ℝ) (hR_nn : ∀ r ∈ Finset.Icc 84931 87233, 0 ≤ R_wt r)
    {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    {prefVal : ℝ} (hpref_nn : 0 ≤ prefVal) {prefBox : IBox2} (hpref : prefBox.mem prefVal)
    (hR_eq : ∀ r ∈ Finset.Icc 84931 87233,
      R_wt r * Real.exp (σ * (r : ℝ)) =
        prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)))
    (S : Fin 11 → Fin 11 → ℕ → ℝ)
    (hPSD : ∀ r ∈ Finset.Icc 84931 87233, ∀ n < D,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) *
        (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ n)
    {freqG : List (ℕ × List (List CBox2))}
    (hfreq_ms : freqG.map Prod.fst = List.range K_freq)
    (hG : ∀ entry ∈ freqG, ∀ s₁ s₂ : Fin 11,
      (cmatGet2 entry.2 s₁ s₂).mem
        (genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ entry.1)))
    {blkHi : List ℤ} (hblkHi_len : blkHi.length = 13)
    (hblks : ∀ i (hi : i < 13),
      (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) K_oct Nt
        sigRadNum sigRadDen freqG).hi ≤ blkHi[i]'(by omega))
    {hiScaled : ℤ}
    (hhi : 2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ))
    (hfinal :
      let loBox := prefBox.mulFast ⟨0, max 0 blkHi.sum⟩
      (loBox.hi + hiScaled) * 40 * (10 : ℤ) ^ 22 ≤
        (target : ℤ) * 23685317815 * (8 * (K_oct : ℤ))) :
    ∑ r ∈ Finset.Icc 84931 87233,
      R_wt r *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r) ≤
      ((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42) := by
  set H : ℕ := 4 * K_oct
  have hH : 0 < H := by omega
  have h2H : 2 * H = 8 * K_oct := by omega
  set σ_rad : ℝ := (sigRadNum : ℝ) / (sigRadDen : ℝ)
  set K_rad : Fin 11 → ℕ → ℝ := fun s r => trialKernel012 s r / (10000000000 : ℝ)
  have hquad := dft_quad_sum_upper_le (H := H) (D := D) (r1 := 84931) (r2 := 87233)
    hH (by omega) (by omega) h87233_D σ R_wt hR_nn K_rad S hPSD
  have hconj := fun (m : ℕ) (hm1 : 1 ≤ m) (hmH : m < H) =>
    dft_quad_conj_symm (H := H) (D := D) (r1 := 84931) (r2 := 87233) (m := m)
      hH σ R_wt K_rad S hm1 hmH
  set F : ℕ → ℂ := fun m =>
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
        ((prefVal * Real.exp (σ_rad * (r : ℝ)) * K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
          (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
      genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)
  have hF_eq : ∀ m,
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
          ((R_wt r * K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
            Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (2 * H) ^ (-(r : ℤ))) ^ m) *
        genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (2 * H) ^ m) = F m := by
    intro m
    simp only [F, h2H]
    refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
    have hsum : (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
        ((R_wt r * K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
          Complex.exp ((σ : ℂ) * (r : ℂ)) * (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) =
        ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
          ((prefVal * Real.exp (σ_rad * (r : ℝ)) * K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
            (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hre := hR_eq r hr
      have hexpC : Complex.exp ((σ : ℂ) * (r : ℂ)) = ((Real.exp (σ * (r : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexpC, ← Complex.ofReal_mul]
      have hmulR : R_wt r * K_rad s₁ r * K_rad s₂ r * Real.exp (σ * (r : ℝ)) =
          prefVal * Real.exp (σ_rad * (r : ℝ)) * K_rad s₁ r * K_rad s₂ r := by
        calc R_wt r * K_rad s₁ r * K_rad s₂ r * Real.exp (σ * (r : ℝ))
            = (R_wt r * Real.exp (σ * (r : ℝ))) * K_rad s₁ r * K_rad s₂ r := by ring
          _ = prefVal * Real.exp (σ_rad * (r : ℝ)) * K_rad s₁ r * K_rad s₂ r := by rw [hre]
      rw [hmulR]
    rw [hsum]
  simp_rw [hF_eq] at hquad hconj
  -- Fold the `2 * H` sum into `m = 0`, `1 ≤ m < K_freq`, `K_freq ≤ m < H`, and `m = H`
  have hfold_2H : (∑ m ∈ Finset.range (2 * H), F m).re =
      (F 0).re + 2 * ∑ m ∈ Finset.Ico 1 K_freq, (F m).re +
        2 * ∑ m ∈ Finset.Ico K_freq H, (F m).re + (F H).re := by
    have hsplit1 : Finset.range (2 * H) =
        {0} ∪ Finset.Ico 1 H ∪ {H} ∪ Finset.Ico (H + 1) (2 * H) := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hpair : ∑ m ∈ Finset.Ico (H + 1) (2 * H), (F m).re =
        ∑ m ∈ Finset.Ico 1 H, (F m).re := by
      refine Finset.sum_bij (fun m _ => 2 * H - m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
      · intro m1 hm1 m2 hm2 heq; rw [Finset.mem_Ico] at hm1 hm2; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨2 * H - m, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro m hm; rw [Finset.mem_Ico] at hm
        have hc := hconj (2 * H - m) (by omega) (by omega)
        have h2m : 2 * H - (2 * H - m) = m := by omega
        rw [h2m] at hc
        rw [hc, Complex.star_def, Complex.conj_re]
    rw [Complex.re_sum, hsplit1]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2; omega)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2; omega)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2; omega)]
    simp only [Finset.sum_singleton]
    rw [hpair]
    have hIco_split : ∑ m ∈ Finset.Ico 1 H, (F m).re =
        ∑ m ∈ Finset.Ico 1 K_freq, (F m).re + ∑ m ∈ Finset.Ico K_freq H, (F m).re :=
      (Finset.sum_Ico_consecutive (fun m => (F m).re) hK1 hKH).symm
    rw [hIco_split]; ring
  -- Bound the low-frequency real sum `(F 0).re + 2 * ∑ m ∈ Ico 1 K_freq, (F m).re` via the 13 blocks
  set G_real : ℕ → Fin 11 → Fin 11 → ℂ := fun m s₁ s₂ =>
    genPoly D (S s₁ s₂) (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)
  set innerSum : ℝ :=
    (freqG.map (fun entry =>
      (if entry.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
              Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1) *
          G_real entry.1 s₁ s₂).re)).sum
  have hlo_factor : (F 0).re + 2 * ∑ m ∈ Finset.Ico 1 K_freq, (F m).re = prefVal * innerSum := by
    have hFm_pull : ∀ m, (F m).re = prefVal *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
              Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          G_real m s₁ s₂).re := by
      intro m
      have hC : F m = (prefVal : ℂ) *
          ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
              ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
            G_real m s₁ s₂ := by
        simp only [F, G_real, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
        rw [← mul_assoc, Finset.mul_sum]
        have hsum : (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((prefVal * Real.exp (σ_rad * (r : ℝ)) * K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) =
            ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
              (prefVal : ℂ) * (((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          have hexpC : Complex.exp ((σ_rad : ℂ) * (r : ℂ)) = ((Real.exp (σ_rad * (r : ℝ)) : ℝ) : ℂ) := by
            rw [Complex.ofReal_exp]; congr 1; push_cast; ring
          rw [hexpC]; push_cast; ring
        rw [hsum]
      rw [hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    -- Rewrite `innerSum` using `freqG.map Prod.fst = List.range K_freq`
    have hmap_range : ∀ (f : ℕ → ℝ),
        (freqG.map (fun e => f e.1)).sum = ∑ m ∈ Finset.range K_freq, f m := by
      intro f
      have : freqG.map (fun e => f e.1) = (freqG.map Prod.fst).map f := by simp [List.map_map]
      rw [this, hfreq_ms, ← Fin.sum_univ_eq_sum_range]
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    have hsplit_range : ∑ m ∈ Finset.range K_freq,
        (if m = 0 then (1 : ℝ) else 2) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
              ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
            G_real m s₁ s₂).re =
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
              Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ 0) *
          G_real 0 s₁ s₂).re +
        2 * ∑ m ∈ Finset.Ico 1 K_freq,
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
              ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
            G_real m s₁ s₂).re := by
      have hrg : Finset.range K_freq = insert 0 (Finset.Ico 1 K_freq) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrg, Finset.sum_insert (by simp)]
      simp only [↓reduceIte, one_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Finset.mem_Ico] at hm
      have hne : m ≠ 0 := by omega
      simp [hne]
    have hinner_rg := hmap_range (fun m => (if m = 0 then (1 : ℝ) else 2) *
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
          ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
            Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
            (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
        G_real m s₁ s₂).re)
    change innerSum = _ at hinner_rg
    rw [hinner_rg, hsplit_range, mul_add, ← mul_assoc, mul_comm prefVal 2,
      mul_assoc]
    simp_rw [hFm_pull, ← Finset.mul_sum]
  -- Bound `innerSum ≤ blkHi.sum / iScale2` by swapping sum over `freqG` and the 13 blocks
  have hinner_le : innerSum ≤ (blkHi.sum : ℝ) / (iScale2 : ℝ) := by
    have hmeta := inner2RBlks_meta
    have hswap_entry : ∀ entry ∈ freqG,
        (if entry.1 = 0 then (1 : ℝ) else 2) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
              ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1) *
            G_real entry.1 s₁ s₂).re =
        (inner2RBlks.map (fun blk =>
          (if entry.1 = 0 then (1 : ℝ) else 2) *
            (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
              (∑ r ∈ Finset.Ico blk.a blk.b,
                ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                  Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                  (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1) *
              G_real entry.1 s₁ s₂).re)).sum := by
      intro entry _
      have hIcc : Finset.Icc 84931 87233 = Finset.Ico 84931 87234 := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hpart : ∀ s₁ s₂ : Fin 11,
          ∑ r ∈ Finset.Icc 84931 87233,
            ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
              Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1 =
          (inner2RBlks.map (fun blk =>
            ∑ r ∈ Finset.Ico blk.a blk.b,
              ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1)).sum := by
        intro s₁ s₂
        rw [hIcc]
        have h := sum_Ico_of_blocks_complex
          (g := fun r => ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
            Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
            (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1)
          (A0 := 84931) (B0 := 87234) (inner2RBlks.map (fun blk => (blk.a, blk.b)))
          (by decide) (by decide) (by decide) (by decide)
          (by
            intro i hi
            have hi' : i < 12 := by simp only [List.length_map, hmeta.1] at hi; omega
            interval_cases i <;> decide)
        rw [← h, List.map_map]; exact congrArg List.sum (List.map_congr_left (fun _ _ => rfl))
      simp_rw [hpart]
      -- Pull `List.sum` out of `Finset.sum`, `* G_real`, `.re`, and `wt *`
      have hsum_list : ∀ {α : Type} (xs : List α) (f : α → Fin 11 → Fin 11 → ℂ),
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (xs.map (fun x => f x s₁ s₂)).sum * G_real entry.1 s₁ s₂).re =
          (xs.map (fun x => (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, f x s₁ s₂ * G_real entry.1 s₁ s₂).re)).sum := by
        intro α xs f
        induction xs with
        | nil => simp
        | cons x xs' ih =>
          simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, Complex.add_re, ih]
      have hmul_list : ∀ (c : ℝ) (xs : List ℝ), c * xs.sum = (xs.map (c * ·)).sum := by
        intro c xs
        induction xs with
        | nil => simp
        | cons x xs' ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]
      rw [hsum_list inner2RBlks (fun blk s₁ s₂ =>
        ∑ r ∈ Finset.Ico blk.a blk.b,
          ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
            Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
            (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1), hmul_list]
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun _ _ => rfl))
    -- Swap `freqG` and `inner2RBlks` list sums
    have hlist_swap : ∀ {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℝ),
        (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
        (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
      intro α β xs ys f
      induction xs with
      | nil => induction ys with | nil => simp | cons _ _ ih => simp [ih]
      | cons x xs' ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        clear ih
        induction ys with
        | nil => simp
        | cons y ys' ihy => simp only [List.map_cons, List.sum_cons]; linarith
    have hinner_eq : innerSum =
        (inner2RBlks.map (fun blk =>
          (freqG.map (fun entry =>
            (if entry.1 = 0 then (1 : ℝ) else 2) *
              (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
                (∑ r ∈ Finset.Ico blk.a blk.b,
                  ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                    Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                    (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1) *
                G_real entry.1 s₁ s₂).re)).sum)).sum := by
      unfold innerSum
      have hcongr : freqG.map (fun entry =>
          (if entry.1 = 0 then (1 : ℝ) else 2) *
            (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
              (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
                ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                  Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                  (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1) *
              G_real entry.1 s₁ s₂).re) =
          freqG.map (fun entry =>
            (inner2RBlks.map (fun blk =>
              (if entry.1 = 0 then (1 : ℝ) else 2) *
                (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
                  (∑ r ∈ Finset.Ico blk.a blk.b,
                    ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                      Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                      (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1) *
                  G_real entry.1 s₁ s₂).re)).sum) :=
        List.map_congr_left hswap_entry
      rw [hcongr]
      exact hlist_swap freqG inner2RBlks _
    rw [hinner_eq]
    have hsum13 : ∀ (f : ℕ → ℝ) (g : ℕ → ℤ),
        (∀ i < 13, f i ≤ (g i : ℝ) / (iScale2 : ℝ)) →
        ((List.range 13).map f).sum ≤ (((List.range 13).map g).sum : ℝ) / (iScale2 : ℝ) := by
      intro f g hfg
      have hgen : ∀ (xs : List ℕ), (∀ i ∈ xs, f i ≤ (g i : ℝ) / (iScale2 : ℝ)) →
          (xs.map f).sum ≤ ((xs.map g).sum : ℝ) / (iScale2 : ℝ) := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons x xs' ih =>
          intro h; simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
          exact add_le_add (h x (List.mem_cons_self)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
      exact hgen (List.range 13) (fun i hi => hfg i (List.mem_range.mp hi))
    have hlhs_eq :
        (inner2RBlks.map (fun blk =>
          (freqG.map (fun entry =>
            (if entry.1 = 0 then (1 : ℝ) else 2) *
              (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
                (∑ r ∈ Finset.Ico blk.a blk.b,
                  ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                    Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                    (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1) *
                G_real entry.1 s₁ s₂).re)).sum)).sum =
        ((List.range 13).map (fun i =>
          let blk := inner2RBlks.getD i inner2RadBlkDef
          (freqG.map (fun entry =>
            (if entry.1 = 0 then (1 : ℝ) else 2) *
              (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
                (∑ r ∈ Finset.Ico blk.a blk.b,
                  ((K_rad s₁ r * K_rad s₂ r : ℝ) : ℂ) *
                    Complex.exp ((σ_rad : ℂ) * (r : ℂ)) *
                    (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ entry.1) *
                G_real entry.1 s₁ s₂).re)).sum)).sum := by
      refine congrArg List.sum (List.ext_getElem (by simp [hmeta.1]) (fun i hi _ => ?_))
      have hi13 : i < 13 := by simp [hmeta.1] at hi; exact hi
      simp only [List.getElem_map, List.getElem_range,
        List.getD_eq_getElem inner2RBlks inner2RadBlkDef (by rw [hmeta.1]; exact hi13)]
    have hrhs_eq : blkHi.sum = ((List.range 13).map (fun i => blkHi.getD i 0)).sum := by
      refine congrArg List.sum (List.ext_getElem (by simp [hblkHi_len]) (fun i hi _ => ?_))
      have hi13 : i < 13 := by rw [hblkHi_len] at hi; exact hi
      simp only [List.getElem_map, List.getElem_range,
        List.getD_eq_getElem blkHi 0 (by rw [hblkHi_len]; exact hi13)]
    rw [hlhs_eq, hrhs_eq]
    refine hsum13 _ _ (fun i hi => ?_)
    have hblk_mem_list : inner2RBlks.getD i inner2RadBlkDef ∈ inner2RBlks := by
      rw [List.getD_eq_getElem inner2RBlks inner2RadBlkDef (by rw [hmeta.1]; exact hi)]
      exact List.getElem_mem _
    have hbm := mem_evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef)
      (List.all_eq_true.mp hmeta.2.2.2.2 _ hblk_mem_list) hK_oct hNt hden hsig_nn (G_real := G_real) hG
    have hle_i := hblks i hi
    rw [List.getD_eq_getElem blkHi 0 (by rw [hblkHi_len]; exact hi)]
    exact hbm.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle_i) iScale2_pos.le)
  -- Bound `prefVal * innerSum` via `prefBox.mulFast ⟨0, max 0 blkHi.sum⟩`
  have hlo_bound : (F 0).re + 2 * ∑ m ∈ Finset.Ico 1 K_freq, (F m).re ≤
      ((prefBox.mulFast ⟨0, max 0 blkHi.sum⟩).hi : ℝ) / (iScale2 : ℝ) := by
    rw [hlo_factor]
    have hmax_le : innerSum ≤ ((max 0 blkHi.sum : ℤ) : ℝ) / (iScale2 : ℝ) :=
      hinner_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0 : ℤ) blkHi.sum) iScale2_pos.le)
    have hmem_max : (⟨0, max 0 blkHi.sum⟩ : IBox2).mem (((max 0 blkHi.sum : ℤ) : ℝ) / (iScale2 : ℝ)) := by
      constructor
      · simp only [Int.cast_zero, zero_div]
        exact div_nonneg (by exact_mod_cast le_max_left (0 : ℤ) blkHi.sum) iScale2_pos.le
      · exact le_rfl
    exact (mul_le_mul_of_nonneg_left hmax_le hpref_nn).trans (IBox2.mem_mulFast hpref hmem_max).2
  have hhi_re : 2 * ∑ m ∈ Finset.Ico K_freq H, (F m).re + (F H).re ≤
      (hiScaled : ℝ) / (iScale2 : ℝ) := by
    have h1 : ∑ m ∈ Finset.Ico K_freq H, (F m).re ≤ ∑ m ∈ Finset.Ico K_freq H, ‖F m‖ :=
      Finset.sum_le_sum (fun m _ => Complex.re_le_norm (F m))
    have h2 : (F H).re ≤ ‖F H‖ := Complex.re_le_norm (F H)
    have hhi' : 2 * ∑ m ∈ Finset.Ico K_freq H, ‖F m‖ + ‖F H‖ ≤ (hiScaled : ℝ) / (iScale2 : ℝ) := by
      simpa only [F, K_rad, H] using hhi
    linarith
  have htot : (∑ m ∈ Finset.range (2 * H), F m).re ≤
      (((prefBox.mulFast ⟨0, max 0 blkHi.sum⟩).hi + hiScaled : ℤ) : ℝ) / (iScale2 : ℝ) := by
    rw [hfold_2H, Int.cast_add, add_div]
    linarith
  have hfinal_r : ((((prefBox.mulFast ⟨0, max 0 blkHi.sum⟩).hi + hiScaled : ℤ) : ℝ) / (iScale2 : ℝ)) /
      ((2 * H : ℕ) : ℝ) ≤ ((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42) := by
    have hfin_r : ((((prefBox.mulFast ⟨0, max 0 blkHi.sum⟩).hi + hiScaled : ℤ) : ℝ) * 40 * (10 : ℝ) ^ 22) ≤
        (target : ℝ) * 23685317815 * (8 * (K_oct : ℝ)) := by
      exact_mod_cast hfinal
    have h2H_pos : (0 : ℝ) < ((2 * H : ℕ) : ℝ) := by positivity
    rw [div_div, div_le_div_iff₀ (mul_pos iScale2_pos h2H_pos) (by positivity)]
    have h2H_cast : ((2 * H : ℕ) : ℝ) = 8 * (K_oct : ℝ) := by rw [h2H]; push_cast; ring
    rw [h2H_cast]
    have hsc : (iScale2 : ℝ) = (10 : ℝ) ^ 20 := by norm_num [iScale2]
    rw [hsc]
    have hmul := mul_le_mul_of_nonneg_right hfin_r (show (0 : ℝ) ≤ (10 : ℝ) ^ 20 by positivity)
    linarith
  exact hquad.trans ((div_le_div_of_nonneg_right htot (by positivity)).trans hfinal_r)

end Inner2RadialBlocks

end PrimeGap186
