import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertLoEngine

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertLoFast

/-!
## Precomputed Low-Frequency Batch Evaluation

Precomputes the `m`-independent stepped moments (`stepMoms2`), exponential envelopes
(`expSplit2`), and radial `uPow` bounds as top-level constants so each `TrialIHCertLo*`
module runs a single `decide +kernel` call with low peak memory.
-/

/-- Precompute the `n` stepped moment lists `[moms, stepMoms2 moms, ...]`. -/
def precompStepMoms (cBox dBox : IBox2) : ℕ → List IBox2 → List (List IBox2)
  | 0, _ => []
  | rem + 1, moms => moms :: precompStepMoms cBox dBox rem (stepMoms2 cBox dBox moms)

/-- Evaluate degrees `e = 0..12` of a precomputed `P`-block. -/
def evalPBlockPre (basis : List CBox2) (z_jc : CBox2) (remBox expNeg : IBox2) :
    List (List IBox2) → List CBox2
  | [] => []
  | moms :: rest =>
      let err := errFromBoxes remBox expNeg (moms.getD 0 (IBox2.ofInt 0))
      evalBlockFromBasis2 z_jc moms basis err :: evalPBlockPre basis z_jc remBox expNeg rest

private lemma evalPBlockPre_precompStepMoms (basis : List CBox2) (z_jc : CBox2)
    (remBox expNeg cBox dBox : IBox2) :
    ∀ (n : ℕ) (moms : List IBox2),
      evalPBlockPre basis z_jc remBox expNeg (precompStepMoms cBox dBox n moms) =
        evalPBlockDegsAux basis z_jc remBox expNeg cBox dBox n moms
  | 0, _ => rfl
  | n + 1, moms => by
      simp only [precompStepMoms, evalPBlockPre, evalPBlockDegsAux,
        evalPBlockPre_precompStepMoms basis z_jc remBox expNeg cBox dBox n (stepMoms2 cBox dBox moms)]

/-- Precompute the `n` stepped `(moms, uPow)` pairs for a `Q`-block. -/
def precompQBlockDegs (cBox dBox uMaxBox : IBox2) :
    ℕ → List IBox2 → IBox2 → List (List IBox2 × IBox2)
  | 0, _, _ => []
  | rem + 1, moms, uPow =>
      (moms, uPow) :: precompQBlockDegs cBox dBox uMaxBox rem
        (stepMoms2 cBox dBox moms) (uPow.mulFast uMaxBox)

/-- Evaluate degrees `k = 0..12` of a precomputed `Q`-block. -/
def evalQBlockPre (basis : List CBox2) (z_jc : CBox2) (remBox expPos : IBox2) :
    List (List IBox2 × IBox2) → List CBox2
  | [] => []
  | (moms, uPow) :: rest =>
      let err := errFromBoxes remBox expPos uPow
      evalBlockFromBasis2 z_jc moms basis err :: evalQBlockPre basis z_jc remBox expPos rest

private lemma evalQBlockPre_precompQBlockDegs (basis : List CBox2) (z_jc : CBox2)
    (remBox expPos cBox dBox uMaxBox : IBox2) :
    ∀ (n : ℕ) (moms : List IBox2) (uPow : IBox2),
      evalQBlockPre basis z_jc remBox expPos (precompQBlockDegs cBox dBox uMaxBox n moms uPow) =
        evalQBlockDegsAux basis z_jc remBox expPos cBox dBox uMaxBox n moms uPow
  | 0, _, _ => rfl
  | n + 1, moms, uPow => by
      simp only [precompQBlockDegs, evalQBlockPre, evalQBlockDegsAux,
        evalQBlockPre_precompQBlockDegs basis z_jc remBox expPos cBox dBox uMaxBox n
          (stepMoms2 cBox dBox moms) (uPow.mulFast uMaxBox)]

/-- Precompute all `m`-independent data for a list of `P`-blocks. -/
def precompPBlocks (blocks : List (ℕ × ℕ × ℕ × List IBox2)) :
    List (ℕ × IBox2 × List (List IBox2)) :=
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
  blocks.map (fun blk =>
    let jc : ℕ := blk.2.2.1
    let moms := blk.2.2.2
    let expNeg := IBox2.expSplit2 (-(jc : ℤ)) 4000
    let cBox := IBox2.ofRat (10 * (2 * (jc : ℤ) + 1) * hNum) (2 * hDen)
    (jc, expNeg, precompStepMoms cBox dBox 13 moms))

/-- Accumulate precomputed `P`-blocks at frequency `m`. -/
def evalPBlocksFoldPre (basis : List CBox2) (remBox : IBox2) (m : ℕ)
    (blocks : List (ℕ × IBox2 × List (List IBox2))) (init : List CBox2) : List CBox2 :=
  blocks.foldl (fun acc blk =>
    let jc := blk.1
    let expNeg := blk.2.1
    let stepped := blk.2.2
    let z_jc := CBox2.expNegRoot2 65536 m jc 1 4000
    addCBoxLists acc (evalPBlockPre basis z_jc remBox expNeg stepped)) init

private lemma evalPBlocksFoldPre_precompPBlocks (basis : List CBox2) (remBox : IBox2) (m : ℕ) :
    ∀ (blocks : List (ℕ × ℕ × ℕ × List IBox2)) (init : List CBox2),
      evalPBlocksFoldPre basis remBox m (precompPBlocks blocks) init =
        evalPBlocksFold basis remBox m blocks init
  | [], _ => rfl
  | blk :: rest, init => by
      unfold evalPBlocksFoldPre precompPBlocks evalPBlocksFold
      dsimp only
      simp only [List.map_cons, List.foldl_cons]
      rw [evalPBlockPre_precompStepMoms]
      exact evalPBlocksFoldPre_precompPBlocks basis remBox m rest _

/-- Precompute all `m`-independent data for a list of `Q`-blocks. -/
def precompQBlocks (blocks : List (ℕ × ℕ × ℕ × List IBox2)) :
    List (ℕ × IBox2 × List (List IBox2 × IBox2)) :=
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  let dBox := IBox2.ofRat (10 * 2048 * hNum) hDen
  blocks.map (fun blk =>
    let a : ℕ := blk.1
    let b : ℕ := blk.2.1
    let jc : ℕ := blk.2.2.1
    let moms := blk.2.2.2
    let expPos := IBox2.expSplit2 (jc : ℤ) 4000
    let cBox := (IBox2.ofRat (10 * ((jc : ℤ) + 20) * hNum) hDen).sub (IBox2.ofInt 9)
    let ua : ℤ := Int.natAbs (10 * ((a : ℤ) + 20) * hNum - 9 * hDen)
    let ub : ℤ := Int.natAbs (10 * (((b - 1 : ℕ) : ℤ) + 20) * hNum - 9 * hDen)
    let uMaxBox := IBox2.ofRat (intMaxFast ua ub) hDen
    let uPow0 := IBox2.ofInt ((b - a : ℕ) : ℤ)
    (jc, expPos, precompQBlockDegs cBox dBox uMaxBox 13 moms uPow0))

/-- Single-block step for precomputed `Q`-blocks at frequency `m`. -/
def qBlockStepPre (basis : List CBox2) (remBox : IBox2) (m : ℕ)
    (acc : List CBox2) (blk : ℕ × IBox2 × List (List IBox2 × IBox2)) : List CBox2 :=
  let jc := blk.1
  let expPos := blk.2.1
  let stepped := blk.2.2
  let z_jc := CBox2.expPosConjRoot2 65536 m jc 1 4000
  addCBoxLists acc (evalQBlockPre basis z_jc remBox expPos stepped)

/-- Accumulate precomputed `Q`-blocks at frequency `m`. -/
def evalQBlocksFoldPre (basis : List CBox2) (remBox : IBox2) (m : ℕ)
    (blocks : List (ℕ × IBox2 × List (List IBox2 × IBox2))) : List CBox2 :=
  let init := List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0))
  blocks.foldl (qBlockStepPre basis remBox m) init

private lemma evalQBlocksFoldPre_aux (basis : List CBox2) (remBox : IBox2) (m : ℕ) :
    ∀ (blocks : List (ℕ × ℕ × ℕ × List IBox2)) (init : List CBox2),
      (precompQBlocks blocks).foldl (qBlockStepPre basis remBox m) init =
        blocks.foldl (qBlockStep basis remBox m) init
  | [], _ => rfl
  | blk :: rest, init => by
      unfold precompQBlocks
      dsimp only
      simp only [List.map_cons, List.foldl_cons]
      dsimp only [qBlockStepPre, qBlockStep]
      rw [evalQBlockPre_precompQBlockDegs]
      exact evalQBlocksFoldPre_aux basis remBox m rest _

private lemma evalQBlocksFoldPre_precompQBlocks (basis : List CBox2) (remBox : IBox2) (m : ℕ)
    (blocks : List (ℕ × ℕ × ℕ × List IBox2)) :
    evalQBlocksFoldPre basis remBox m (precompQBlocks blocks) =
      evalQBlocksFold basis remBox m blocks :=
  evalQBlocksFoldPre_aux basis remBox m blocks _

/-- Top-level precomputed `P` and `Q` block tables (cached once by kernel WHNF). -/
def pSharedPre : List (ℕ × IBox2 × List (List IBox2)) := precompPBlocks pBlocksShared
def pTail68225Pre : List (ℕ × IBox2 × List (List IBox2)) := precompPBlocks pBlocksTail68225
def pTail49152Pre : List (ℕ × IBox2 × List (List IBox2)) := precompPBlocks pBlocksTail49152
def pTail46580Pre : List (ℕ × IBox2 × List (List IBox2)) := precompPBlocks pBlocksTail46580
def qShell0Pre : List (ℕ × IBox2 × List (List IBox2 × IBox2)) := precompQBlocks qBlocksShell0
def qShell1Pre : List (ℕ × IBox2 × List (List IBox2 × IBox2)) := precompQBlocks qBlocksShell1
def qShell2Pre : List (ℕ × IBox2 × List (List IBox2 × IBox2)) := precompQBlocks qBlocksShell2

/-- Evaluate `threeShellFreqRe m` using the precomputed top-level `P` and `Q` block tables. -/
def evalAllShellsPrecomp (m : ℕ) : IBox2 :=
  let uNeg : CBox2 := ⟨IBox2.ofRat (-2048) 4000, IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)⟩
  let uPos : CBox2 := ⟨IBox2.ofRat 2048 4000, (IBox2.pi.mulFast (IBox2.ofRat (2 * (m : ℤ)) 256)).neg⟩
  let basisP := evalBasis2 uNeg 26
  let basisQ := evalBasis2 uPos 26
  let remBox := remBoxForM m
  let zero13 := List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0))
  let pShared := evalPBlocksFoldPre basisP remBox m pSharedPre zero13
  let p0 := evalPBlocksFoldPre basisP remBox m pTail68225Pre pShared
  let p1 := evalPBlocksFoldPre basisP remBox m pTail49152Pre pShared
  let p2 := evalPBlocksFoldPre basisP remBox m pTail46580Pre pShared
  let q0 := evalQBlocksFoldPre basisQ remBox m qShell0Pre
  let q1 := evalQBlocksFoldPre basisQ remBox m qShell1Pre
  let q2 := evalQBlocksFoldPre basisQ remBox m qShell2Pre
  let s0 := evalRescaledTable2 q0 p0
  let s1 := evalRescaledTable2 q1 p1
  let s2 := evalRescaledTable2 q2 p2
  let tot := (s0.re.add s1.re).add s2.re
  if m == 0 then tot else tot.add tot

theorem evalAllShellsPrecomp_eq (m : ℕ) :
    evalAllShellsPrecomp m = evalAllShellsAtFreq2 m := by
  unfold evalAllShellsPrecomp evalAllShellsAtFreq2
    pSharedPre pTail68225Pre pTail49152Pre pTail46580Pre qShell0Pre qShell1Pre qShell2Pre
  dsimp only
  rw [evalPBlocksFoldPre_precompPBlocks, evalPBlocksFoldPre_precompPBlocks,
    evalPBlocksFoldPre_precompPBlocks, evalPBlocksFoldPre_precompPBlocks,
    evalQBlocksFoldPre_precompQBlocks, evalQBlocksFoldPre_precompQBlocks,
    evalQBlocksFoldPre_precompQBlocks]

/-- Check a batch of `(m, targetBox)` enclosures using precomputed block tables. -/
def checkFreqBatch (entries : List (ℕ × IBox2)) : Bool :=
  entries.all (fun p => checkBoxSub (evalAllShellsPrecomp p.1) p.2)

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
    rw [evalAllShellsPrecomp_eq] at h1
    exact certify_freq_box h1) hidx hlo hhi

end TrialIHCertLoFast

end PrimeGap186
