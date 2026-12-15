import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertMargPref

open scoped BigOperators

namespace PrimeGap186

section TrialJCertPEngine

/-- Certified `IBox` enclosure for `profSqPolyErr jc W D`. -/
def profSqPolyErrBox (jc W D : ℕ) : IBox :=
  let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100))
  let B1 := wh.mulFast (IBox.ofRat 1 100)
  let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5))
  let B2 := wh.mulFast (IBox.ofRat 907 5)
  let r1 := B1.mulFast A1.invPos
  let r2 := B2.mulFast A2.invPos
  let d1 := A1.mulFast ((IBox.ofInt 1).sub r1)
  let d2 := A2.mulFast ((IBox.ofInt 1).sub r2)
  let num1 := (IBox.ofInt ((D + 1 : ℕ) : ℤ)).sub ((IBox.ofInt (D : ℤ)).mulFast r1)
  let num2 := (IBox.ofInt ((D + 1 : ℕ) : ℤ)).sub ((IBox.ofInt (D : ℤ)).mulFast r2)
  let t1 := (IBox.ofRat 441 40000).mulFast ((num1.mulFast (r1.pow D)).mulFast (d1.mulFast d1).invPos)
  let t2 := (IBox.ofRat 32041 40000).mulFast ((num2.mulFast (r2.pow D)).mulFast (d2.mulFast d2).invPos)
  let t3 := (IBox.ofRat 3759 362780000).mulFast ((r1.pow D).mulFast d1.invPos)
  let t4 := (IBox.ofRat 3409413 18139000).mulFast ((r2.pow D).mulFast d2.invPos)
  (t1.add t2).add (t3.add t4)

lemma mem_profSqPolyErrBox (jc W D : ℕ)
    (hA1 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).lo)
    (hA2 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).lo)
    (hD1 : 0 < (((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).mulFast
      ((IBox.ofInt 1).sub (((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 1 100)).mulFast
        ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).invPos))).lo)
    (hD2 : 0 < (((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mulFast
      ((IBox.ofInt 1).sub (((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
        ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos))).lo)
    (hD1sq : 0 < ((((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).mulFast
      ((IBox.ofInt 1).sub (((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 1 100)).mulFast
        ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).invPos))).mulFast
      (((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).mulFast
      ((IBox.ofInt 1).sub (((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 1 100)).mulFast
        ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).invPos)))).lo)
    (hD2sq : 0 < ((((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mulFast
      ((IBox.ofInt 1).sub (((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
        ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos))).mulFast
      (((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mulFast
      ((IBox.ofInt 1).sub (((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
        ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos)))).lo) :
    (profSqPolyErrBox jc W D).mem (profSqPolyErr jc W D) := by
  have htc : (IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mem (trialCellMidpoint jc : ℝ) := by
    have h1 := IBox.mem_ofRat ((2 * (jc : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
    have heq : (((2 * (jc : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint jc : ℝ) := by
      unfold trialCellMidpoint trialMesh; push_cast; ring
    rwa [heq] at h1
  have hwh : (IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mem ((W : ℝ) * (trialMesh : ℝ)) := by
    have h1 := IBox.mem_ofRat ((W : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
    have heq : (((W : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (W : ℝ) * (trialMesh : ℝ) := by
      unfold trialMesh; push_cast; ring
    rwa [heq] at h1
  have h100 : (IBox.ofRat 1 100).mem (1 / 100 : ℝ) := by simpa using IBox.mem_ofRat 1 (by decide : (0 : ℤ) < 100)
  have h907 : (IBox.ofRat 907 5).mem (907 / 5 : ℝ) := by simpa using IBox.mem_ofRat 907 (by decide : (0 : ℤ) < 5)
  have hA1m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).mem
      (1 + (trialCellMidpoint jc : ℝ) / 100) := by
    have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h100); convert h using 1; ring
  have hB1m : ((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 1 100)).mem
      ((W : ℝ) * (trialMesh : ℝ) / 100) := by
    have h := IBox.mem_mulFast hwh h100; convert h using 1; ring
  have hA2m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mem
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
    have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h907); convert h using 1; ring
  have hB2m : ((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mem
      ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) := by
    have h := IBox.mem_mulFast hwh h907; convert h using 1; ring
  have hr1 := IBox.mem_mulFast hB1m (IBox.mem_invPos hA1m hA1)
  have hr2 := IBox.mem_mulFast hB2m (IBox.mem_invPos hA2m hA2)
  have hd1 := IBox.mem_mulFast hA1m (IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr1)
  have hd2 := IBox.mem_mulFast hA2m (IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr2)
  have hnum1 := IBox.mem_sub (IBox.mem_ofInt ((D + 1 : ℕ) : ℤ))
    (IBox.mem_mulFast (IBox.mem_ofInt (D : ℤ)) hr1)
  have hnum2 := IBox.mem_sub (IBox.mem_ofInt ((D + 1 : ℕ) : ℤ))
    (IBox.mem_mulFast (IBox.mem_ofInt (D : ℤ)) hr2)
  have ht1 := IBox.mem_mulFast (by simpa using IBox.mem_ofRat 441 (by decide : (0 : ℤ) < 40000))
    (IBox.mem_mulFast (IBox.mem_mulFast hnum1 (IBox.mem_pow hr1 D)) (IBox.mem_invPos (IBox.mem_mulFast hd1 hd1) hD1sq))
  have ht2 := IBox.mem_mulFast (by simpa using IBox.mem_ofRat 32041 (by decide : (0 : ℤ) < 40000))
    (IBox.mem_mulFast (IBox.mem_mulFast hnum2 (IBox.mem_pow hr2 D)) (IBox.mem_invPos (IBox.mem_mulFast hd2 hd2) hD2sq))
  have ht3 := IBox.mem_mulFast (by simpa using IBox.mem_ofRat 3759 (by decide : (0 : ℤ) < 362780000))
    (IBox.mem_mulFast (IBox.mem_pow hr1 D) (IBox.mem_invPos hd1 hD1))
  have ht4 := IBox.mem_mulFast (by simpa using IBox.mem_ofRat 3409413 (by decide : (0 : ℤ) < 18139000))
    (IBox.mem_mulFast (IBox.mem_pow hr2 D) (IBox.mem_invPos hd2 hD2))
  unfold profSqPolyErrBox profSqPolyErr; dsimp only
  have hsum := IBox.mem_add (IBox.mem_add ht1 ht2) (IBox.mem_add ht3 ht4)
  convert hsum using 1
  simp only [div_eq_mul_inv]; push_cast; ring

/-- Step a moment list `L_k = ∑ g(j) * v^k` by one factor `(α + β * v)`. -/
def stepLinearMoms (α β : IBox) : List IBox → List IBox
  | [] => []
  | [_] => []
  | m0 :: m1 :: rest => (α.mulFast m0).add (β.mulFast m1) :: stepLinearMoms α β (m1 :: rest)

lemma length_stepLinearMoms (α β : IBox) (L : List IBox) :
    (stepLinearMoms α β L).length = L.length - 1 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      cases t with
      | nil => rfl
      | cons b r => simp [stepLinearMoms, ih]

lemma mem_stepLinearMoms {α β : ℝ} {αB βB : IBox} (hα : αB.mem α) (hβ : βB.mem β)
    {S : Finset ℕ} {g v : ℕ → ℝ} {L : List IBox}
    (hL : ∀ k (hk : k < L.length), (L[k]'hk).mem (∑ j ∈ S, g j * (v j) ^ k)) :
    ∀ k (hk : k < (stepLinearMoms αB βB L).length),
      ((stepLinearMoms αB βB L)[k]'hk).mem (∑ j ∈ S, (g j * (α + β * v j)) * (v j) ^ k) := by
  induction L generalizing g with
  | nil => intro k hk; simp [stepLinearMoms] at hk
  | cons a t ih =>
      cases t with
      | nil => intro k hk; simp [stepLinearMoms] at hk
      | cons b r =>
          intro k hk
          cases k with
          | zero =>
              have h0 := hL 0 (by simp)
              have h1 := hL 1 (by simp)
              have hadd := IBox.mem_add (IBox.mem_mulFast hα h0) (IBox.mem_mulFast hβ h1)
              have heq : α * (∑ j ∈ S, g j * (v j) ^ 0) + β * (∑ j ∈ S, g j * (v j) ^ 1) =
                  ∑ j ∈ S, (g j * (α + β * v j)) * (v j) ^ 0 := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun j _ => by ring)
              rw [heq] at hadd
              simpa [stepLinearMoms] using hadd
          | succ k' =>
              have hk' : k' < (stepLinearMoms αB βB (b :: r)).length := by
                simpa [stepLinearMoms] using hk
              have hsub : ∀ i (hi : i < (b :: r).length), ((b :: r)[i]'hi).mem (∑ j ∈ S, (g j * v j) * (v j) ^ i) := by
                intro i hi
                have h1 := hL (i + 1) (by simpa using hi)
                have heq : ∑ j ∈ S, g j * (v j) ^ (i + 1) = ∑ j ∈ S, (g j * v j) * (v j) ^ i :=
                  Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
                simpa [heq] using h1
              have hrec := ih hsub k' hk'
              have heq : ∑ j ∈ S, (g j * v j * (α + β * v j)) * (v j) ^ k' =
                  ∑ j ∈ S, (g j * (α + β * v j)) * (v j) ^ (k' + 1) :=
                Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
              simpa [stepLinearMoms, heq] using hrec

/-- Collect `N` stepped 0-th moments `∑ g(j) * (α + β * v)^r` (`r = 0..N-1`). -/
def collectSteppedMoms (α β : IBox) (widenErr : ℤ) : ℕ → List IBox → List IBox
  | 0, _ => []
  | r + 1, L => (L.getD 0 (IBox.ofInt 0)).widen widenErr ::
      collectSteppedMoms α β widenErr r (stepLinearMoms α β L)

lemma mem_collectSteppedMoms {α β : ℝ} {αB βB : IBox} (hα : αB.mem α) (hβ : βB.mem β)
    {S : Finset ℕ} {g h v : ℕ → ℝ} {widenErr : ℤ} (hw : 0 ≤ widenErr)
    (hgh : ∀ r, |(∑ j ∈ S, h j * (α + β * v j) ^ r) - (∑ j ∈ S, g j * (α + β * v j) ^ r)| ≤
      (widenErr : ℝ) / (iScale : ℝ)) :
    ∀ N (L : List IBox), N ≤ L.length →
      (∀ k (hk : k < L.length), (L[k]'hk).mem (∑ j ∈ S, g j * (v j) ^ k)) →
      ∀ r < N, ((collectSteppedMoms αB βB widenErr N L).getD r (IBox.ofInt 0)).mem
        (∑ j ∈ S, h j * (α + β * v j) ^ r) := by
  intro N
  induction N generalizing g h with
  | zero => intro _ _ _ r hr; omega
  | succ N' ih =>
      intro L hLN hL r hr
      cases r with
      | zero =>
          have h0 : (L.getD 0 (IBox.ofInt 0)).mem (∑ j ∈ S, g j * (v j) ^ 0) := by
            have hlt : 0 < L.length := by omega
            rw [List.getD_eq_getElem _ _ hlt]; exact hL 0 hlt
          have h0' : (L.getD 0 (IBox.ofInt 0)).mem (∑ j ∈ S, g j * (α + β * v j) ^ 0) := by
            simpa using h0
          simpa [collectSteppedMoms] using IBox.mem_widen h0' (hgh 0)
      | succ r' =>
          have hstep := mem_stepLinearMoms hα hβ hL
          have hlen : N' ≤ (stepLinearMoms αB βB L).length := by
            rw [length_stepLinearMoms]; omega
          have hgh' : ∀ t, |(∑ j ∈ S, (h j * (α + β * v j)) * (α + β * v j) ^ t) -
              (∑ j ∈ S, (g j * (α + β * v j)) * (α + β * v j) ^ t)| ≤ (widenErr : ℝ) / (iScale : ℝ) := by
            intro t
            have h1 : ∑ j ∈ S, (h j * (α + β * v j)) * (α + β * v j) ^ t = ∑ j ∈ S, h j * (α + β * v j) ^ (t + 1) :=
              Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
            have h2 : ∑ j ∈ S, (g j * (α + β * v j)) * (α + β * v j) ^ t = ∑ j ∈ S, g j * (α + β * v j) ^ (t + 1) :=
              Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
            rw [h1, h2]; exact hgh (t + 1)
          have hrec := ih hgh' (stepLinearMoms αB βB L) hlen hstep r' (by omega)
          have heq : ∑ j ∈ S, (h j * (α + β * v j)) * (α + β * v j) ^ r' =
              ∑ j ∈ S, h j * (α + β * v j) ^ (r' + 1) :=
            Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
          simpa [collectSteppedMoms, heq] using hrec

/-- Compute `36` raw moments `∑_{j ∈ [a,b)} (8 * f j) * ((j - jc_sup) / 1400)^r` (`r = 0..35`)
from a polynomial `pBox` approximating `8 * f j` in `u_sub = (j - jc_sub) / W_sub` with error `≤ errF / iScale`. -/
def subBlockRawMoms (a b jc_sub W_sub jc_sup : ℕ) (pBox : List IBox) (errF : ℤ) : List IBox :=
  let D := pBox.length
  let sps := shiftedPowSums a b jc_sub (D + 36)
  let base := (List.range 36).map (fun k =>
    (List.range D).foldl (fun acc d =>
      acc.add ((pBox.getD d (IBox.ofInt 0)).mulFast
        (IBox.ofRat (sps.getD (d + k) 0) ((W_sub : ℤ) ^ (d + k))))) (IBox.ofInt 0))
  let α := IBox.ofRat ((jc_sub : ℤ) - (jc_sup : ℤ)) 1400
  let β := IBox.ofRat (W_sub : ℤ) 1400
  collectSteppedMoms α β (((b - a : ℕ) : ℤ) * errF) 36 base

lemma mem_subBlockRawMoms {a b jc_sub W_sub jc_sup : ℕ}
    (hab : a ≤ b) (hW : 0 < W_sub)
    (hsup : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc_sup : ℝ)| ≤ (1400 : ℝ))
    {pBox : List IBox} {pReal : List ℝ} (hpm : PolyMem pBox pReal)
    {f : ℕ → ℝ} {errF : ℤ} (herrF_nn : 0 ≤ errF)
    (hf : ∀ j ∈ Finset.Ico a b,
      |8 * f j - evalPoly pReal (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ))| ≤ (errF : ℝ) / (iScale : ℝ)) :
    ∀ r < 36, ((subBlockRawMoms a b jc_sub W_sub jc_sup pBox errF).getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc_sup : ℝ)) / 1400) ^ r) := by
  set D := pBox.length
  set sps := shiftedPowSums a b jc_sub (D + 36)
  set base := (List.range 36).map (fun k =>
    (List.range D).foldl (fun acc d =>
      acc.add ((pBox.getD d (IBox.ofInt 0)).mulFast
        (IBox.ofRat (sps.getD (d + k) 0) ((W_sub : ℤ) ^ (d + k))))) (IBox.ofInt 0))
  have hbase : ∀ k (hk : k < base.length), (base[k]'hk).mem
      (∑ j ∈ Finset.Ico a b, evalPoly pReal (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ)) *
        (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ)) ^ k) := by
    intro k hk
    have hk36 : k < 36 := by simpa [base] using hk
    have hfold : ∀ m (hm : m ≤ D),
        ((List.range m).foldl (fun acc d =>
          acc.add ((pBox.getD d (IBox.ofInt 0)).mulFast
            (IBox.ofRat (sps.getD (d + k) 0) ((W_sub : ℤ) ^ (d + k))))) (IBox.ofInt 0)).mem
          (∑ d ∈ Finset.range m, (pReal.getD d 0) *
            (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ)) ^ (d + k))) := by
      intro m
      induction m with
      | zero => intro _; simpa using IBox.mem_ofInt 0
      | succ m' ih =>
          intro hm
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
          refine IBox.mem_add (ih (by omega)) (IBox.mem_mulFast ?_ ?_)
          · have hm'_lt : m' < pBox.length := by dsimp [D] at hm; omega
            have hm'_lt2 : m' < pReal.length := by rw [← hpm.length_eq]; exact hm'_lt
            rw [List.getD_eq_getElem _ _ hm'_lt, List.getD_eq_getElem _ _ hm'_lt2]
            exact hpm.getElem m' hm'_lt
          · have hden : (0 : ℤ) < (W_sub : ℤ) ^ (m' + k) := by positivity
            have h1 := IBox.mem_ofRat (sps.getD (m' + k) 0) hden
            have hsps := shiftedPowSums_getD a b jc_sub (D + 36) hab (by omega : m' + k ≤ D + 36)
            have heq : ((sps.getD (m' + k) 0 : ℤ) : ℝ) / (((W_sub : ℤ) ^ (m' + k) : ℤ) : ℝ) =
                ∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ)) ^ (m' + k) := by
              dsimp only [sps]; rw [hsps]; push_cast; rw [Finset.sum_div]
              refine Finset.sum_congr rfl (fun j _ => ?_); rw [div_pow]
            rwa [heq] at h1
    have hD := hfold D le_rfl
    have heq : (∑ d ∈ Finset.range D, (pReal.getD d 0) *
          (∑ j ∈ Finset.Ico a b, (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ)) ^ (d + k))) =
        ∑ j ∈ Finset.Ico a b, evalPoly pReal (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ)) *
          (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ)) ^ k := by
      trans ∑ j ∈ Finset.Ico a b, ∑ d ∈ Finset.range D, (pReal.getD d 0) *
          (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ)) ^ (d + k)
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun d _ => by rw [Finset.mul_sum])
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        have hD_len : D = pReal.length := hpm.length_eq
        rw [hD_len, evalPoly_eq_sum, Finset.sum_mul, Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hd' : d < pReal.length := Finset.mem_range.mp hd
        simp [hd', List.getD_eq_getElem _ _ hd', pow_add]; ring
    rw [heq] at hD
    simpa [base] using hD
  have hα : (IBox.ofRat ((jc_sub : ℤ) - (jc_sup : ℤ)) 1400).mem (((jc_sub : ℝ) - (jc_sup : ℝ)) / 1400) := by
    have h := IBox.mem_ofRat ((jc_sub : ℤ) - (jc_sup : ℤ)) (by decide : (0 : ℤ) < 1400)
    push_cast at h; exact h
  have hβ : (IBox.ofRat (W_sub : ℤ) 1400).mem ((W_sub : ℝ) / 1400) := by
    have h := IBox.mem_ofRat (W_sub : ℤ) (by decide : (0 : ℤ) < 1400)
    push_cast at h; exact h
  have hu_eq : ∀ j : ℕ, ((jc_sub : ℝ) - (jc_sup : ℝ)) / 1400 +
      ((W_sub : ℝ) / 1400) * (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ)) =
      ((j : ℝ) - (jc_sup : ℝ)) / 1400 := by
    intro j
    have hWr : ((W_sub : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hW)
    field_simp [hWr]; ring
  have hgh : ∀ r, |(∑ j ∈ Finset.Ico a b, (8 * f j) * (((jc_sub : ℝ) - (jc_sup : ℝ)) / 1400 +
        ((W_sub : ℝ) / 1400) * (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ))) ^ r) -
      (∑ j ∈ Finset.Ico a b, evalPoly pReal (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ)) *
        (((jc_sub : ℝ) - (jc_sup : ℝ)) / 1400 +
        ((W_sub : ℝ) / 1400) * (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ))) ^ r)| ≤
      ((((b - a : ℕ) : ℤ) * errF : ℤ) : ℝ) / (iScale : ℝ) := by
    intro r
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.Ico a b, _|
        ≤ ∑ j ∈ Finset.Ico a b, |(8 * f j - evalPoly pReal (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ))) *
            (((j : ℝ) - (jc_sup : ℝ)) / 1400) ^ r| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => le_of_eq ?_))
          rw [hu_eq]; ring_nf
      _ ≤ ∑ j ∈ Finset.Ico a b, (errF : ℝ) / (iScale : ℝ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [abs_mul, abs_pow]
          have hu1 : |((j : ℝ) - (jc_sup : ℝ)) / 1400| ≤ 1 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1400), div_le_one (by norm_num)]
            exact hsup j hj
          have hpow1 : |((j : ℝ) - (jc_sup : ℝ)) / 1400| ^ r ≤ 1 := pow_le_one₀ (abs_nonneg _) hu1
          calc |8 * f j - evalPoly pReal (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ))| *
                |((j : ℝ) - (jc_sup : ℝ)) / 1400| ^ r
              ≤ |8 * f j - evalPoly pReal (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ))| * 1 :=
                mul_le_mul_of_nonneg_left hpow1 (abs_nonneg _)
            _ ≤ (errF : ℝ) / (iScale : ℝ) := by rw [mul_one]; exact hf j hj
      _ = ((((b - a : ℕ) : ℤ) * errF : ℤ) : ℝ) / (iScale : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; push_cast; ring
  have hcm := mem_collectSteppedMoms hα hβ (mul_nonneg (Int.natCast_nonneg _) herrF_nn) hgh 36 base
    (by simp [base]) hbase
  intro r hr
  have h1 := hcm r hr
  have heq : ∑ j ∈ Finset.Ico a b, (8 * f j) * (((jc_sub : ℝ) - (jc_sup : ℝ)) / 1400 +
        ((W_sub : ℝ) / 1400) * (((j : ℝ) - (jc_sub : ℝ)) / (W_sub : ℝ))) ^ r =
      ∑ j ∈ Finset.Ico a b, (8 * f j) * (((j : ℝ) - (jc_sup : ℝ)) / 1400) ^ r :=
    Finset.sum_congr rfl (fun j _ => by rw [hu_eq])
  rwa [heq] at h1

/-- Add two `List IBox` elementwise. -/
def addIBoxLists : List IBox → List IBox → List IBox
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x.add y :: addIBoxLists xs ys

lemma mem_addIBoxLists {xs ys : List IBox} {f g : ℕ → ℝ} {n : ℕ}
    (hx : xs.length = n) (hy : ys.length = n)
    (hxf : ∀ r < n, (xs.getD r (IBox.ofInt 0)).mem (f r))
    (hyg : ∀ r < n, (ys.getD r (IBox.ofInt 0)).mem (g r)) :
    (addIBoxLists xs ys).length = n ∧
    ∀ r < n, ((addIBoxLists xs ys).getD r (IBox.ofInt 0)).mem (f r + g r) := by
  induction n generalizing xs ys f g with
  | zero =>
      cases xs <;> cases ys <;> simp_all [addIBoxLists]
  | succ n' ih =>
      cases xs with
      | nil => simp at hx
      | cons x xt =>
          cases ys with
          | nil => simp at hy
          | cons y yt =>
              have hrec := ih (f := fun r => f (r + 1)) (g := fun r => g (r + 1))
                (by simpa using hx) (by simpa using hy)
                (fun r hr => by simpa using hxf (r + 1) (by omega))
                (fun r hr => by simpa using hyg (r + 1) (by omega))
              refine ⟨by simp [addIBoxLists, hrec.1], fun r hr => ?_⟩
              cases r with
              | zero => simpa [addIBoxLists] using IBox.mem_add (hxf 0 (by omega)) (hyg 0 (by omega))
              | succ r' => simpa [addIBoxLists] using hrec.2 r' (by omega)

/-- Checker for one shared `[0, 35265)` super-block `(A, B, jc_sup)` assembled from `subs`. -/
def checkPCommonSB (A B jc_sup : ℕ) (subs : List (ℕ × ℕ × ℕ × ℕ)) (target : List IBox) : Bool :=
  let scale8 := IBox.ofRat (8 * 2742997 * 10000000000000000) (258046918656 * 212181325411832)
  let chainOk :=
    decide (subs.length > 0 ∧ (subs.getD 0 (0, 0, 0, 0)).1 = A ∧
      (subs.getD (subs.length - 1) (0, 0, 0, 0)).2.1 = B ∧ B ≤ 35265 ∧
      jc_sup ≤ A + 1400 ∧ B ≤ jc_sup + 1401 ∧ target.length = 36) &&
    (List.range (subs.length - 1)).all (fun i =>
      (subs.getD i (0, 0, 0, 0)).2.1 == (subs.getD (i + 1) (0, 0, 0, 0)).1)
  let geomOk := subs.all (fun blk =>
    let a := blk.1; let b := blk.2.1; let jc := blk.2.2.1; let W := blk.2.2.2
    let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
    let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
    let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100))
    let B1 := wh.mulFast (IBox.ofRat 1 100)
    let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5))
    let B2 := wh.mulFast (IBox.ofRat 907 5)
    let D1 := A1.mulFast ((IBox.ofInt 1).sub (B1.mulFast A1.invPos))
    let D2 := A2.mulFast ((IBox.ofInt 1).sub (B2.mulFast A2.invPos))
    decide (a < b ∧ 0 < W ∧ jc ≤ a + W ∧ b ≤ jc + W + 1 ∧
      0 < A1.lo ∧ 0 < A2.lo ∧ 0 < D1.lo ∧ 0 < D2.lo ∧
      0 < (D1.mulFast D1).lo ∧ 0 < (D2.mulFast D2).lo ∧
      0 < ((IBox.ofInt 1).sub (B2.mulFast A2.invPos)).lo))
  let computed := subs.foldl (fun acc blk =>
    let a := blk.1; let b := blk.2.1; let jc := blk.2.2.1; let W := blk.2.2.2
    let pBox := polyScaleBox (IBox.ofInt 8) (normWeightLtCPolyBox jc W 13)
    let errF := (scale8.mulFast (profSqPolyErrBox jc W 13)).hi
    addIBoxLists acc (subBlockRawMoms a b jc W jc_sup pBox errF))
    (List.replicate 36 (IBox.ofInt 0))
  chainOk && geomOk &&
  (List.range 36).all (fun r =>
    let cb := computed.getD r (IBox.ofInt 0)
    let tb := target.getD r (IBox.ofInt 0)
    decide (tb.lo ≤ cb.lo ∧ cb.hi ≤ tb.hi))

/-- Certified `W = 1400` raw-moment block list for `[0, 35265)` (shared by all 7 caps). -/
private def pCommonSub_0 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 72, 36, 36), (72, 154, 113, 41), (154, 246, 200, 46), (246, 352, 299, 53), (352, 472, 412, 60), (472, 608, 540, 68), (608, 764, 686, 78), (764, 942, 853, 89), (942, 1144, 1043, 101), (1144, 1374, 1259, 115), (1374, 1636, 1505, 131), (1636, 1934, 1785, 149), (1934, 2274, 2104, 170), (2274, 2662, 2468, 194)]
def pCommonMoms_0 : List IBox := [⟨2219480673814397234, 2219480673814459836⟩, ⟨-916452436918962197, -916452436918921859⟩, ⟨940647332237869038, 940647332237901817⟩, ⟨-569220933848254947, -569220933848225986⟩, ⟨591460887391872309, 591460887391898946⟩, ⟨-397867379826287395, -397867379826262331⟩, ⟨416255350156276048, 416255350156299968⟩, ⟨-294955903932306277, -294955903932283236⟩, ⟨309960850125536339, 309960850125558691⟩, ⟨-226669440413441509, -226669440413419723⟩, ⟨238945357205882074, 238945357205903386⟩, ⟨-178511254654358338, -178511254654337424⟩, ⟨188614699514729325, 188614699514749897⟩, ⟨-143117875966214392, -143117875966194117⟩, ⟨151486811332386273, 151486811332406288⟩, ⟨-116318552042646208, -116318552042626424⟩, ⟨123292694886475113, 123292694886494689⟩, ⟨-95563481404388051, -95563481404368663⟩, ⟨101407055940035464, 101407055940054686⟩, ⟨-79203053296424805, -79203053296405734⟩, ⟨84123190149526247, 84123190149545181⟩, ⟨-66122420235912019, -66122420235893210⟩, ⟨70282988804547456, 70282988804566151⟩, ⟨-55541562465792447, -55541562465773854⟩, ⟨59073389985025451, 59073389985043950⟩, ⟨-46899139456229591, -46899139456211180⟩, ⟨49907566248140728, 49907566248159061⟩, ⟨-39781662607675796, -39781662607657538⟩, ⟨42352170062504893, 42352170062523086⟩, ⟨-33878538257342157, -33878538257324027⟩, ⟨36080983219396978, 36080983219415047⟩, ⟨-28952553513230571, -28952553513212558⟩, ⟨30844388167043255, 30844388167061217⟩, ⟨-24819935520239285, -24819935520221370⟩, ⟨26448681575852493, 26448681575870362⟩, ⟨-21336540897523150, -21336540897505318⟩]
private def pCommonSub_1 : List (ℕ × ℕ × ℕ × ℕ) := [(2662, 3104, 2883, 221), (3104, 3606, 3355, 251), (3606, 4178, 3892, 286), (4178, 4830, 4504, 326)]
def pCommonMoms_1 : List IBox := [⟨408723473761083739, 408723473761131993⟩, ⟨-28340256575540633, -28340256575516668⟩, ⟨83592353310005382, 83592353310021076⟩, ⟨-10348748931514414, -10348748931502847⟩, ⟨30375359069181921, 30375359069191131⟩, ⟨-4475829892928410, -4475829892920674⟩, ⟨13082952349884085, 13082952349890844⟩, ⟨-2102943216464333, -2102943216458245⟩, ⟨6123627877040601, 6123627877046219⟩, ⟨-1038064887127041, -1038064887121760⟩, ⟨3011881167541872, 3011881167546911⟩, ⟨-529525589510231, -529525589505369⟩, ⟨1531031460376348, 1531031460381083⟩, ⟨-276524498540190, -276524498535551⟩, ⟨796800926368974, 796800926373540⟩, ⟨-146966735229478, -146966735224961⟩, ⟨422065625608520, 422065625612997⟩, ⟨-79185862144867, -79185862140416⟩, ⟨226659042155694, 226659042160124⟩, ⟨-43135285402587, -43135285398174⟩, ⟨123066092716732, 123066092721133⟩, ⟨-23708871142736, -23708871138345⟩, ⟨67423327598294, 67423327602679⟩, ⟨-13129088644066, -13129088639687⟩, ⟨37216782504570, 37216782508945⟩, ⟨-7316533398159, -7316533393787⟩, ⟨20674001723111, 20674001727482⟩, ⟨-4099504821617, -4099504817248⟩, ⟨11547142526522, 11547142530891⟩, ⟨-2307804974723, -2307804970356⟩, ⟨6479990662658, 6479990667027⟩, ⟨-1304528425049, -1304528420683⟩, ⟨3651477083464, 3651477087830⟩, ⟨-740090264998, -740090260633⟩, ⟨2065126257009, 2065126261373⟩, ⟨-421228196644, -421228192279⟩]
private def pCommonSub_2 : List (ℕ × ℕ × ℕ × ℕ) := [(4830, 5572, 5201, 371), (5572, 6418, 5995, 423), (6418, 7382, 6900, 482)]
def pCommonMoms_2 : List IBox := [⟨317058186890715176, 317058186890760361⟩, ⟨-15279658445230928, -15279658445202594⟩, ⟨88665820497306202, 88665820497328329⟩, ⟨-7700114438691182, -7700114438672722⟩, ⟨44384773027320168, 44384773027336208⟩, ⟨-4607045522138056, -4607045522123806⟩, ⟨26401302493616265, 26401302493629121⟩, ⟨-2997703624497134, -2997703624485399⟩, ⟨17085664026521961, 17085664026532772⟩, ⟨-2050461361226487, -2050461361216446⟩, ⟨11626088500218778, 11626088500228172⟩, ⟨-1449876737741613, -1449876737732770⟩, ⟨8179281768887438, 8179281768895811⟩, ⟨-1049763090091768, -1049763090083798⟩, ⟨5892802242069478, 5892802242077099⟩, ⟨-773668784415490, -773668784408169⟩, ⟨4321809784342568, 4321809784349628⟩, ⟨-578105501315809, -578105501308976⟩, ⟨3213841254749332, 3213841254755969⟩, ⟨-436764926121359, -436764926114896⟩, ⟨2416540624109463, 2416540624115775⟩, ⟨-332969929868545, -332969929862367⟩, ⟨1833578904782475, 1833578904788536⟩, ⟨-255755531083408, -255755531077449⟩, ⟨1401796288111537, 1401796288117405⟩, ⟨-197699202833354, -197699202827564⟩, ⟨1078562967155571, 1078562967161292⟩, ⟨-153656007335701, -153656007330044⟩, ⟨834420696762313, 834420696767915⟩, ⟨-119989380356313, -119989380350759⟩, ⟨648614352539796, 648614352545307⟩, ⟨-94086621286932, -94086621281459⟩, ⟨506281872529762, 506281872535202⟩, ⟨-74044567341344, -74044567335934⟩, ⟨396634425864386, 396634425869767⟩, ⟨-58460497011349, -58460497005991⟩]
private def pCommonSub_3 : List (ℕ × ℕ × ℕ × ℕ) := [(7382, 8480, 7931, 549), (8480, 9730, 9105, 625)]
def pCommonMoms_3 : List IBox := [⟨230155360957771636, 230155360957813168⟩, ⟨-5599007816503674, -5599007816475987⟩, ⟨54138976858567550, 54138976858588466⟩, ⟨-2391623795632607, -2391623795615966⟩, ⟨22877972604244941, 22877972604258648⟩, ⟨-1214666353424040, -1214666353412438⟩, ⟨11501660745398585, 11501660745408633⟩, ⟨-671333603785914, -671333603777035⟩, ⟨6294443405456242, 6294443405464228⟩, ⟨-390169134736372, -390169134729073⟩, ⟨3623084650943437, 3623084650950204⟩, ⟨-234452727705092, -234452727698741⟩, ⟨2156538442368531, 2156538442374554⟩, ⟨-144269766808607, -144269766802842⟩, ⟨1314654387140718, 1314654387146276⟩, ⟨-90368313934859, -90368313929464⟩, ⟨815901516130751, 815901516136016⟩, ⟨-57391889783833, -57391889778671⟩, ⟨513456562479444, 513456562484523⟩, ⟨-36852849869122, -36852849864110⟩, ⟨326737501941140, 326737501946097⟩, ⟨-23878154558447, -23878154553534⟩, ⟨209818656192060, 209818656196938⟩, ⟨-15587709504530, -15587709499681⟩, ⟨135762536442843, 135762536447669⟩, ⟨-10240247751595, -10240247746786⟩, ⟨88409669563398, 88409669568190⟩, ⟨-6763764706844, -6763764702065⟩, ⟨57890269982485, 57890269987253⟩, ⟨-4488478557906, -4488478553145⟩, ⟨38087201362943, 38087201367697⟩, ⟨-2990782535505, -2990782530755⟩, ⟨25162956400164, 25162956404909⟩, ⟨-2000016065201, -2000016060459⟩, ⟨16685548486916, 16685548491655⟩, ⟨-1341740349771, -1341740345034⟩]
private def pCommonSub_4 : List (ℕ × ℕ × ℕ × ℕ) := [(9730, 11154, 10442, 712)]
def pCommonMoms_4 : List IBox := [⟨123828321254795244, 123828321254820422⟩, ⟨-832747253162403, -832747253153985⟩, ⟨10684367059384681, 10684367059390560⟩, ⟨-133891536117137, -133891536113243⟩, ⟨1658694254870432, 1658694254873859⟩, ⟨-25590695314977, -25590695311908⟩, ⟨306509312848859, 306509312851833⟩, ⟨-5319413964498, -5319413961598⟩, ⟨61670458593314, 61670458596194⟩, ⟨-1161889775207, -1161889772342⟩, ⟨13052403128747, 13052403131607⟩, ⟨-262198400653, -262198397797⟩, ⟨2856898521878, 2856898524734⟩, ⟨-60547127046, -60547124192⟩, ⟨640466805889, 640466808743⟩, ⟨-14222281204, -14222278350⟩, ⟨146179086340, 146179089194⟩, ⟨-3384878013, -3384875159⟩, ⟨33831755949, 33831758804⟩, ⟨-813994870, -813992016⟩, ⟨7917739859, 7917742713⟩, ⟨-197398226, -197395372⟩, ⟨1869966551, 1869969405⟩, ⟨-48202478, -48199624⟩, ⟨445001347, 445004201⟩, ⟨-11839408, -11836554⟩, ⟨106579443, 106582297⟩, ⟨-2923013, -2920159⟩, ⟨25666163, 25669017⟩, ⟨-725486, -722632⟩, ⟨6209571, 6212425⟩, ⟨-181520, -178666⟩, ⟨1507781, 1510635⟩, ⟨-46362, -43508⟩, ⟨366647, 369501⟩, ⟨-12670, -9816⟩]
private def pCommonSub_5 : List (ℕ × ℕ × ℕ × ℕ) := [(11154, 12776, 11965, 811)]
def pCommonMoms_5 : List IBox := [⟨131277488174086104, 131277488174114777⟩, ⟨-914249757436837, -914249757426372⟩, ⟨14694805843086596, 14694805843094313⟩, ⟨-190488169298235, -190488169293236⟩, ⟨2959678016787925, 2959678016792274⟩, ⟨-47184151947902, -47184151944185⟩, ⟨709562879655651, 709562879659198⟩, ⟨-12711838169725, -12711838166343⟩, ⟨185223523323060, 185223523326394⟩, ⟨-3598885100663, -3598885097374⟩, ⟨50860727330197, 50860727333472⟩, ⟨-1052729675492, -1052729672230⟩, ⟨14443112691962, 14443112695219⟩, ⟨-315128106725, -315128103471⟩, ⟨4200847965134, 4200847968386⟩, ⟨-95960084760, -95960081509⟩, ⟨1243942212937, 1243942216187⟩, ⟨-29608152671, -29608149420⟩, ⟨373520370915, 373520374166⟩, ⟨-9231115620, -9231112369⟩, ⟨113413798402, 113413801652⟩, ⟨-2902382432, -2902379181⟩, ⟨34751506281, 34751509531⟩, ⟨-918898892, -918895641⟩, ⟨10729439150, 10729442401⟩, ⟨-292617705, -292614454⟩, ⟨3334020539, 3334023789⟩, ⟨-93641836, -93638585⟩, ⟨1041713856, 1041717106⟩, ⟨-30093744, -30090494⟩, ⟨327037823, 327041073⟩, ⟨-9707207, -9703957⟩, ⟨103099301, 103102551⟩, ⟨-3141888, -3138638⟩, ⟨32621319, 32624570⟩, ⟨-1020494, -1017243⟩]
private def pCommonSub_6 : List (ℕ × ℕ × ℕ × ℕ) := [(12776, 14624, 13700, 924)]
def pCommonMoms_6 : List IBox := [⟨140115879658075920, 140115879658108578⟩, ⟨-1008151379873014, -1008151379859952⟩, ⟨20357750171865430, 20357750171875736⟩, ⟨-272372291374063, -272372291367416⟩, ⟨5322259412335644, 5322259412341453⟩, ⟨-87489649831875, -87489649827152⟩, ⟨1656279563154598, 1656279563159038⟩, ⟨-30567648526286, -30567648522211⟩, ⟨561219231429869, 561219231433842⟩, ⟨-11223788488672, -11223788484829⟩, ⟨200038642729448, 200038642733254⟩, ⟨-4258224124751, -4258224120995⟩, ⟨73737394929858, 73737394933601⟩, ⟨-1653329120159, -1653329116436⟩, ⟨27839411382192, 27839411385911⟩, ⟨-653043283124, -653043279412⟩, ⟨10700883879168, 10700883882878⟩, ⟨-261371931106, -261371927400⟩, ⟨4170904648283, 4170904651988⟩, ⟨-105709463274, -105709459569⟩, ⟨1643911695346, 1643911699050⟩, ⟨-43116234699, -43116230996⟩, ⟨653857183067, 653857186770⟩, ⟨-17708981550, -17708977846⟩, ⟨262049302136, 262049305839⟩, ⟨-7316065112, -7316061409⟩, ⟨105699045688, 105699049391⟩, ⟨-3037429679, -3037425977⟩, ⟨42869491420, 42869495123⟩, ⟨-1266403628, -1266399925⟩, ⟨17470121552, 17470125255⟩, ⟨-529940499, -529936796⟩, ⟨7149156959, 7149160662⟩, ⟨-222468430, -222464727⟩, ⟨2936376600, 2936380303⟩, ⟨-93654606, -93650903⟩]
private def pCommonSub_7 : List (ℕ × ℕ × ℕ × ℕ) := [(14624, 16728, 15676, 1052)]
def pCommonMoms_7 : List IBox := [⟨150355492779574246, 150355492779611422⟩, ⟨-1113378367450937, -1113378367434596⟩, ⟨28315140475157255, 28315140475171210⟩, ⟨-389552519981921, -389552519972764⟩, ⟨9595278835612250, 9595278835620493⟩, ⟨-162058770475386, -162058770468950⟩, ⟨3870552682965555, 3870552682971597⟩, ⟨-73335426488229, -73335426482964⟩, ⟨1700011922852448, 1700011922857533⟩, ⟨-34877706463622, -34877706458896⟩, ⟨785442884526581, 785442884531222⟩, ⟨-17140062388040, -17140062383570⟩, ⟨375293015030606, 375293015035034⟩, ⟨-8620566010554, -8620566006210⟩, ⟨183664466325217, 183664466329541⟩, ⟨-4410895226301, -4410895222020⟩, ⟨91509758523926, 91509758528197⟩, ⟨-2287001763172, -2287001758922⟩, ⟨46233934285211, 46233934289457⟩, ⟨-1198277902058, -1198277897825⟩, ⟨23620659005970, 23620659010200⟩, ⟨-633188456527, -633188452302⟩, ⟨12178096725478, 12178096729703⟩, ⟨-336934643029, -336934638809⟩, ⟨6326486025378, 6326486029598⟩, ⟨-180343365522, -180343361303⟩, ⟨3307757382460, 3307757386679⟩, ⟨-97008365373, -97008361156⟩, ⟨1738977430489, 1738977434706⟩, ⟨-52404004311, -52404000094⟩, ⟨918596039194, 918596043410⟩, ⟨-28412989784, -28412985568⟩, ⟨487266449649, 487266453865⟩, ⟨-15454771275, -15454767059⟩, ⟨259421832721, 259421836937⟩, ⟨-8430093877, -8430089661⟩]
private def pCommonSub_8 : List (ℕ × ℕ × ℕ × ℕ) := [(16728, 19124, 17926, 1198)]
def pCommonMoms_8 : List IBox := [⟨162296380787139869, 162296380787182194⟩, ⟨-1234668827631478, -1234668827610963⟩, ⟨39633555902849664, 39633555902868844⟩, ⟨-559743623235197, -559743623222091⟩, ⟨17416900734162601, 17416900734175110⟩, ⟨-301741439087671, -301741439078028⟩, ⟨9110871202456563, 9110871202465899⟩, ⟨-176944154444328, -176944154436564⟩, ⟨5189370016441393, 5189370016448991⟩, ⟨-109055819381056, -109055819374383⟩, ⟨3109239175382838, 3109239175389415⟩, ⟨-69455828753695, -69455828747686⟩, ⟨1926581970112628, 1926581970118580⟩, ⟨-45273373524807, -45273373519214⟩, ⟨1222700338960063, 1222700338965622⟩, ⟨-30023322030283, -30023322024958⟩, ⟨790024266684736, 790024266690040⟩, ⟨-20176065324267, -20176065319115⟩, ⟨517621331416403, 517621331421542⟩, ⟨-13701797980543, -13701797975503⟩, ⟨342942824094432, 342942824099462⟩, ⟨-9384566323711, -9384566318748⟩, ⟨229291306644159, 229291306649116⟩, ⟨-6472893683671, -6472893678760⟩, ⟨154471804638115, 154471804643024⟩, ⟨-4490908655745, -4490908650866⟩, ⟨104736686160752, 104736686165629⟩, ⟨-3131363485713, -3131363480858⟩, ⟨71406483036045, 71406483040899⟩, ⟨-2192741404803, -2192741399965⟩, ⟨48915531191491, 48915531196329⟩, ⟨-1541155217801, -1541155212973⟩, ⟨33648615947224, 33648615952051⟩, ⟨-1086690527710, -1086690522891⟩, ⟨23231951140177, 23231951144998⟩, ⟨-768416087870, -768416083054⟩]
private def pCommonSub_9 : List (ℕ × ℕ × ℕ × ℕ) := [(19124, 21854, 20489, 1365)]
def pCommonMoms_9 : List IBox := [⟨176196243769830269, 176196243769878487⟩, ⟨-1375785162894614, -1375785162868751⟩, ⟨55857067013141432, 55857067013168164⟩, ⟨-809088935587561, -809088935568099⟩, ⟨31865886799395530, 31865886799415795⟩, ⟨-565810337955335, -565810337939282⟩, ⟨21640102310540123, 21640102310556895⟩, ⟨-430447282558870, -430447282544986⟩, ⟨16001482021118480, 16001482021132998⟩, ⟨-344189414279292, -344189414266924⟩, ⟨12446489255481245, 12446489255494170⟩, ⟨-284405390016896, -284405390005654⟩, ⟨10012164560044459, 10012164560056198⟩, ⟨-240528581693805, -240528581683426⟩, ⟨8249139167102667, 8249139167113487⟩, ⟨-206961898997205, -206961898987513⟩, ⟨6919542351276543, 6919542351286631⟩, ⟨-180462955420501, -180462955411359⟩, ⟨5885692940336200, 5885692940345694⟩, ⟨-159023130760517, -159023130751828⟩, ⟨5062391768417795, 5062391768426795⟩, ⟨-141331349552606, -141331349544299⟩, ⟨4394103498631693, 4394103498640287⟩, ⟨-126495190087308, -126495190079319⟩, ⟨3843090532448783, 3843090532457026⟩, ⟨-113885916541418, -113885916533703⟩, ⟨3382820461563714, 3382820461571661⟩, ⟨-103047619835605, -103047619828127⟩, ⟨2994101354827284, 2994101354834975⟩, ⟨-93641520070281, -93641520063004⟩, ⟨2662713021306904, 2662713021314371⟩, ⟨-85410516221008, -85410516213909⟩, ⟨2377899625854812, 2377899625862087⟩, ⟨-78155885702679, -78155885695736⟩, ⟨2131379132925552, 2131379132932654⟩, ⟨-71721537449310, -71721537442503⟩]
private def pCommonSub_10 : List (ℕ × ℕ × ℕ × ℕ) := [(21854, 24654, 23254, 1400)]
def pCommonMoms_10 : List IBox := [⟨173356831192085196, 173356831192134650⟩, ⟨-1147913490565402, -1147913490538341⟩, ⟨57804605418347280, 57804605418375826⟩, ⟨-713829078939825, -713829078918737⟩, ⟨34687935651036327, 34687935651058725⟩, ⟨-527699177131106, -527699177113181⟩, ⟨24779313602041942, 24779313602061038⟩, ⟨-424260586171671, -424260586155766⟩, ⟨19274004323473804, 19274004323490768⟩, ⟨-358421489658780, -358421489644299⟩, ⟨15770399293083284, 15770399293098734⟩, ⟨-312833226927412, -312833226913993⟩, ⟨13344713410554439, 13344713410568749⟩, ⟨-279397737518975, -279397737506383⟩, ⟨11565815002154461, 11565815002167874⟩, ⟨-253826968844509, -253826968832581⟩, ⟨10205444524341988, 10205444524354682⟩, ⟨-233637968401844, -233637968390461⟩, ⟨9131445449987686, 9131445449999785⟩, ⟨-217293467924300, -217293467913374⟩, ⟨8262003390861933, 8262003390873531⟩, ⟨-203790790227539, -203790790217001⟩, ⟨7543759381179367, 7543759381190539⟩, ⟨-192448050559798, -192448050549593⟩, ⟨6940428306778693, 6940428306789494⟩, ⟨-182785365102262, -182785365092347⟩, ⟨6426475581112442, 6426475581122925⟩, ⟨-174455207182208, -174455207172550⟩, ⟨5983410252101442, 5983410252111641⟩, ⟨-167199718389999, -167199718380567⟩, ⟨5597512972337536, 5597512972347481⟩, ⟨-160823540681810, -160823540672579⟩, ⟨5258390126407412, 5258390126417134⟩, ⟨-155175961874345, -155175961865296⟩, ⟨4958023665162312, 4958023665171831⟩, ⟨-150138850992009, -150138850983123⟩]
private def pCommonSub_11 : List (ℕ × ℕ × ℕ × ℕ) := [(24654, 27454, 26054, 1400)]
def pCommonMoms_11 : List IBox := [⟨167560631268740230, 167560631268789683⟩, ⟨-916828622317706, -916828622290644⟩, ⟨55866896680561264, 55866896680589811⟩, ⟨-574232241915542, -574232241894454⟩, ⟨33523800659840193, 33523800659862590⟩, ⟨-427346967658157, -427346967640233⟩, ⟨23947157217056662, 23947157217075758⟩, ⟨-345723484868443, -345723484852539⟩, ⟨18626438564426346, 18626438564443309⟩, ⟨-293772247119570, -293772247105089⟩, ⟨15240369901267033, 15240369901282480⟩, ⟨-257801451070911, -257801451057492⟩, ⟨12896090646565720, 12896090646580028⟩, ⟨-231420333191143, -231420333178551⟩, ⟨11176910187733365, 11176910187746780⟩, ⟨-211245023253483, -211245023241554⟩, ⟨9862218271516060, 9862218271528754⟩, ⟨-195316192459409, -195316192448025⟩, ⟨8824288793478475, 8824288793490573⟩, ⟨-182420797134405, -182420797123480⟩, ⟨7984050972991967, 7984050973003565⟩, ⟨-171767652883605, -171767652873067⟩, ⟨7289935682402942, 7289935682414114⟩, ⟨-162818714369300, -162818714359094⟩, ⟨6706875203899973, 6706875203910777⟩, ⟨-155195332856383, -155195332846468⟩, ⟨6210191823191878, 6210191823202359⟩, ⟨-148623299144302, -148623299134642⟩, ⟨5782015199199386, 5782015199209583⟩, ⟨-142899157727641, -142899157718207⟩, ⟨5409086514330671, 5409086514340618⟩, ⟨-137868768957590, -137868768948360⟩, ⟨5081361090733311, 5081361090743031⟩, ⟨-133413220501641, -133413220492590⟩, ⟨4791090094989466, 4791090094998985⟩, ⟨-129439307563580, -129439307554692⟩]
private def pCommonSub_12 : List (ℕ × ℕ × ℕ × ℕ) := [(27454, 30254, 28854, 1400)]
def pCommonMoms_12 : List IBox := [⟨162928734023831693, 162928734023882870⟩, ⟨-752125214914324, -752125214887257⟩, ⟨54319326552312254, 54319326552342295⟩, ⟨-474680956904403, -474680956883308⟩, ⟨32594290192490130, 32594290192513845⟩, ⟨-355738222552919, -355738222534987⟩, ⟨23282813979027124, 23282813979047399⟩, ⟨-289645510053148, -289645510037236⟩, ⟨18109511024671117, 18109511024689146⟩, ⟨-247580628686205, -247580628671715⟩, ⟨14817296618127572, 14817296618143993⟩, ⟨-218455822325697, -218455822312270⟩, ⟨12538015822440019, 12538015822455223⟩, ⟨-197095984394761, -197095984382160⟩, ⟨10866513448694424, 10866513448708670⟩, ⟨-180761009615580, -180761009603643⟩, ⟨9588288793051324, 9588288793064790⟩, ⟨-167864360473119, -167864360461727⟩, ⟨8579154059092739, 8579154059105561⟩, ⟨-157423812463246, -157423812452311⟩, ⟨7762229461446263, 7762229461458541⟩, ⟨-148798739331496, -148798739320949⟩, ⟨7087375118923755, 7087375118935567⟩, ⟨-141553489122271, -141553489112058⟩, ⟨6520495396287252, 6520495396298662⟩, ⟨-135381476104208, -135381476094285⟩, ⟨6037596755658768, 6037596755669825⟩, ⟨-130060679930914, -130060679921248⟩, ⟨5621304368680801, 5621304368691546⟩, ⟨-125426369315686, -125426369306247⟩, ⟨5258727104899188, 5258727104909655⟩, ⟨-121353743458281, -121353743449043⟩, ⟨4940098869983269, 4940098869993488⟩, ⟨-117746524448104, -117746524439044⟩, ⟨4657885760277405, 4657885760287401⟩, ⟨-114529249104466, -114529249095571⟩]
private def pCommonSub_13 : List (ℕ × ℕ × ℕ × ℕ) := [(30254, 33054, 31654, 1400)]
def pCommonMoms_13 : List IBox := [⟨159139440182602878, 159139440182654054⟩, ⟨-630633740761217, -630633740734148⟩, ⟨53053818959819764, 53053818959849805⟩, ⟨-401203800591265, -401203800570169⟩, ⟨31834335581155391, 31834335581179106⟩, ⟨-302850803947455, -302850803929523⟩, ⟨22739714445433265, 22739714445453541⟩, ⟨-248201133242713, -248201133226801⟩, ⟨17686953499393720, 17686953499411751⟩, ⟨-213420077021380, -213420077006891⟩, ⟨14471477105472617, 14471477105489038⟩, ⟨-189338874638160, -189338874624734⟩, ⟨12245337549414786, 12245337549429990⟩, ⟨-171678212871200, -171678212858598⟩, ⟨10612813758717937, 10612813758732181⟩, ⟨-158172339580876, -158172339568942⟩, ⟨9364401267330433, 9364401267343900⟩, ⟨-147509394133127, -147509394121737⟩, ⟨8378805637162054, 8378805637174875⟩, ⟨-138877216374368, -138877216363434⟩, ⟨7580938618443865, 7580938618456143⟩, ⟨-131746105983683, -131746105973136⟩, ⟨6921828946895613, 6921828946907427⟩, ⟨-125755848983434, -125755848973219⟩, ⟨6368175776627717, 6368175776639126⟩, ⟨-120652950688835, -120652950678913⟩, ⟨5896544944756838, 5896544944767895⟩, ⟨-116253839187210, -116253839177543⟩, ⟨5489966737275032, 5489966737285778⟩, ⟨-112422311531285, -112422311521845⟩, ⟨5135850624846902, 5135850624857368⟩, ⟨-109055180696442, -109055180687204⟩, ⟨4824658263010168, 4824658263020388⟩, ⟨-106072843217604, -106072843208547⟩, ⟨4549031455829774, 4549031455839772⟩, ⟨-103412905750422, -103412905741527⟩]
private def pCommonSub_14 : List (ℕ × ℕ × ℕ × ℕ) := [(33054, 35265, 34159, 1105)]
def pCommonMoms_14 : List IBox := [⟨123404776164236381, 123404776164276805⟩, ⟨-241782064852441, -241782064833563⟩, ⟨25650768178633419, 25650768178649880⟩, ⟨-90467237958204, -90467237947180⟩, ⟨9596767754004297, 9596767754014284⟩, ⟨-40295340491998, -40295340484266⟩, ⟨4274297959214450, 4274297959221686⟩, ⟨-19542976484176, -19542976478014⟩, ⟨2072934580740863, 2072934580746774⟩, ⟨-9970451029342, -9970451023978⟩, ⟨1057545968138560, 1057545968143794⟩, ⟨-5260593140395, -5260593135450⟩, ⟨557970847217685, 557970847222560⟩, ⟨-2842856590110, -2842856585392⟩, ⟨301526781635333, 301526781640013⟩, ⟨-1564097177781, -1564097173189⟩, ⟨165893760125091, 165893760129664⟩, ⟨-872618159131, -872618154607⟩, ⟨92552216319974, 92552216324486⟩, ⟨-492292015658, -492292011174⟩, ⟨52213436440502, 52213436444981⟩, ⟨-280270725169, -280270720708⟩, ⟨29725873462811, 29725873467268⟩, ⟨-160778672824, -160778668375⟩, ⟨17052305819284, 17052305823732⟩, ⟨-92825447197, -92825442755⟩, ⟨9845092764170, 9845092768610⟩, ⟨-53888333259, -53888328821⟩, ⟨5715389670599, 5715389675035⟩, ⟨-31433491144, -31433486710⟩, ⟨3333820713206, 3333820717640⟩, ⟨-18412027359, -18412022926⟩, ⟨1952764716227, 1952764720660⟩, ⟨-10824515415, -10824510984⟩, ⟨1148036197023, 1148036201455⟩, ⟨-6384626477, -6384622046⟩]

def pCommonBlocks15 : List (ℕ × ℕ × ℕ × List IBox) := [
  (0, 2662, 1331, pCommonMoms_0),
  (2662, 4830, 3746, pCommonMoms_1),
  (4830, 7382, 6106, pCommonMoms_2),
  (7382, 9730, 8556, pCommonMoms_3),
  (9730, 11154, 10442, pCommonMoms_4),
  (11154, 12776, 11965, pCommonMoms_5),
  (12776, 14624, 13700, pCommonMoms_6),
  (14624, 16728, 15676, pCommonMoms_7),
  (16728, 19124, 17926, pCommonMoms_8),
  (19124, 21854, 20489, pCommonMoms_9),
  (21854, 24654, 23254, pCommonMoms_10),
  (24654, 27454, 26054, pCommonMoms_11),
  (27454, 30254, 28854, pCommonMoms_12),
  (30254, 33054, 31654, pCommonMoms_13),
  (33054, 35265, 34159, pCommonMoms_14)
]

private lemma pCommonSB_ok_0 : checkPCommonSB 0 2662 1331 pCommonSub_0 pCommonMoms_0 = true := by decide +kernel
private lemma pCommonSB_ok_1 : checkPCommonSB 2662 4830 3746 pCommonSub_1 pCommonMoms_1 = true := by decide +kernel
private lemma pCommonSB_ok_2 : checkPCommonSB 4830 7382 6106 pCommonSub_2 pCommonMoms_2 = true := by decide +kernel
private lemma pCommonSB_ok_3 : checkPCommonSB 7382 9730 8556 pCommonSub_3 pCommonMoms_3 = true := by decide +kernel
private lemma pCommonSB_ok_4 : checkPCommonSB 9730 11154 10442 pCommonSub_4 pCommonMoms_4 = true := by decide +kernel
private lemma pCommonSB_ok_5 : checkPCommonSB 11154 12776 11965 pCommonSub_5 pCommonMoms_5 = true := by decide +kernel
private lemma pCommonSB_ok_6 : checkPCommonSB 12776 14624 13700 pCommonSub_6 pCommonMoms_6 = true := by decide +kernel
private lemma pCommonSB_ok_7 : checkPCommonSB 14624 16728 15676 pCommonSub_7 pCommonMoms_7 = true := by decide +kernel
private lemma pCommonSB_ok_8 : checkPCommonSB 16728 19124 17926 pCommonSub_8 pCommonMoms_8 = true := by decide +kernel
private lemma pCommonSB_ok_9 : checkPCommonSB 19124 21854 20489 pCommonSub_9 pCommonMoms_9 = true := by decide +kernel
private lemma pCommonSB_ok_10 : checkPCommonSB 21854 24654 23254 pCommonSub_10 pCommonMoms_10 = true := by decide +kernel
private lemma pCommonSB_ok_11 : checkPCommonSB 24654 27454 26054 pCommonSub_11 pCommonMoms_11 = true := by decide +kernel
private lemma pCommonSB_ok_12 : checkPCommonSB 27454 30254 28854 pCommonSub_12 pCommonMoms_12 = true := by decide +kernel
private lemma pCommonSB_ok_13 : checkPCommonSB 30254 33054 31654 pCommonSub_13 pCommonMoms_13 = true := by decide +kernel
private lemma pCommonSB_ok_14 : checkPCommonSB 33054 35265 34159 pCommonSub_14 pCommonMoms_14 = true := by decide +kernel

private lemma mem_pCommonSB_of_check {A B jc_sup : ℕ} {subs : List (ℕ × ℕ × ℕ × ℕ)}
    {target : List IBox} (hok : checkPCommonSB A B jc_sup subs target = true)
    {f : ℕ → ℝ} (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    ∀ r < 36, (target.getD r (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico A B, (8 * f j) * (((j : ℝ) - (jc_sup : ℝ)) / 1400) ^ r) := by
  unfold checkPCommonSB at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨hchain_b, hlink⟩, hgeom⟩, hcmp⟩
  rcases of_decide_eq_true hchain_b with ⟨hlen_pos, hstart, hend, hB35, hjc_lo, hjc_hi, _⟩
  set scale8 := IBox.ofRat (8 * 2742997 * 10000000000000000) (258046918656 * 212181325411832)
  have hsc8 : scale8.mem (8 * ((trialMesh : ℝ) / (cNorm : ℝ))) := by
    have h1 := IBox.mem_ofRat (8 * 2742997 * 10000000000000000) (by decide : (0 : ℤ) < 258046918656 * 212181325411832)
    have heq : ((8 * 2742997 * 10000000000000000 : ℤ) : ℝ) / ((258046918656 * 212181325411832 : ℤ) : ℝ) =
        8 * ((trialMesh : ℝ) / (cNorm : ℝ)) := by
      unfold trialMesh cNorm; push_cast; ring
    rwa [heq] at h1
  have hsub_mem : ∀ k (hk : k < subs.length),
      let blk := subs.getD k (0, 0, 0, 0)
      let pBox := polyScaleBox (IBox.ofInt 8) (normWeightLtCPolyBox blk.2.2.1 blk.2.2.2 13)
      let errF := (scale8.mulFast (profSqPolyErrBox blk.2.2.1 blk.2.2.2 13)).hi
      A ≤ blk.1 ∧ blk.2.1 ≤ B ∧
      ∀ r < 36, ((subBlockRawMoms blk.1 blk.2.1 blk.2.2.1 blk.2.2.2 jc_sup pBox errF).getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (jc_sup : ℝ)) / 1400) ^ r) := by
    have hmono : ∀ i j, i ≤ j → j < subs.length →
        (subs.getD i (0, 0, 0, 0)).1 ≤ (subs.getD j (0, 0, 0, 0)).1 := by
      intro i j hij hj
      induction j with
      | zero =>
          have hi0 : i = 0 := by omega
          subst hi0; exact le_rfl
      | succ j' ih =>
          by_cases hij' : i ≤ j'
          · have hlt_i := ih hij' (by omega)
            have hgb := of_decide_eq_true (List.all_eq_true.mp hgeom (subs.getD j' (0, 0, 0, 0))
              (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
            have hch := beq_iff_eq.mp (List.all_eq_true.mp hlink j' (List.mem_range.mpr (by omega)))
            omega
          · have hij1 : i = j' + 1 := by omega
            subst hij1; exact le_rfl
    intro k hk
    set blk := subs.getD k (0, 0, 0, 0)
    have hblk_mem : blk ∈ subs := by rw [show blk = subs[k]'hk from List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hgb := of_decide_eq_true (List.all_eq_true.mp hgeom blk hblk_mem)
    rcases hgb with ⟨hab, hW, hjl, hjh, hA1, hA2, hD1, hD2, hD1sq, hD2sq, homr2⟩
    have hA_le : A ≤ blk.1 := by rw [← hstart]; exact hmono 0 k (Nat.zero_le k) hk
    have hb_le : blk.2.1 ≤ B := by
      by_cases hlast : k = subs.length - 1
      · rw [← hend]; subst hlast; exact le_rfl
      · have hch := beq_iff_eq.mp (List.all_eq_true.mp hlink k (List.mem_range.mpr (by omega)))
        have h1 := hmono (k + 1) (subs.length - 1) (by omega) (by omega)
        have hgl := of_decide_eq_true (List.all_eq_true.mp hgeom (subs.getD (subs.length - 1) (0, 0, 0, 0))
          (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
        have hlast_lt := hgl.1
        have hblk_eq : blk.2.1 = (subs.getD k (0, 0, 0, 0)).2.1 := rfl
        omega
    refine ⟨hA_le, hb_le, ?_⟩
    have hB2_lt : ((907 / 5 : ℝ) * ((blk.2.2.2 : ℝ) * (trialMesh : ℝ))) <
        1 + (907 / 5 : ℝ) * (trialCellMidpoint blk.2.2.1 : ℝ) := by
      have hA2_r : (0 : ℝ) < 1 + (907 / 5 : ℝ) * (trialCellMidpoint blk.2.2.1 : ℝ) := by
        unfold trialCellMidpoint trialMesh; positivity
      have htc : (IBox.ofRat ((2 * (blk.2.2.1 : ℤ) + 1) * 2742997) (2 * 258046918656)).mem (trialCellMidpoint blk.2.2.1 : ℝ) := by
        have h1 := IBox.mem_ofRat ((2 * (blk.2.2.1 : ℤ) + 1) * 2742997) (by decide : (0 : ℤ) < 2 * 258046918656)
        have heq : (((2 * (blk.2.2.1 : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint blk.2.2.1 : ℝ) := by
          unfold trialCellMidpoint trialMesh; push_cast; ring
        rwa [heq] at h1
      have hwh : (IBox.ofRat ((blk.2.2.2 : ℤ) * 2742997) 258046918656).mem ((blk.2.2.2 : ℝ) * (trialMesh : ℝ)) := by
        have h1 := IBox.mem_ofRat ((blk.2.2.2 : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
        have heq : (((blk.2.2.2 : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (blk.2.2.2 : ℝ) * (trialMesh : ℝ) := by
          unfold trialMesh; push_cast; ring
        rwa [heq] at h1
      have h907 : (IBox.ofRat 907 5).mem (907 / 5 : ℝ) := by simpa using IBox.mem_ofRat 907 (by decide : (0 : ℤ) < 5)
      have hA2m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (blk.2.2.1 : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mem
          (1 + (907 / 5 : ℝ) * (trialCellMidpoint blk.2.2.1 : ℝ)) := by
        have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h907); convert h using 1; ring
      have hB2m : ((IBox.ofRat ((blk.2.2.2 : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mem
          ((907 / 5 : ℝ) * ((blk.2.2.2 : ℝ) * (trialMesh : ℝ))) := by
        have h := IBox.mem_mulFast hwh h907; convert h using 1; ring
      have hr2 := IBox.mem_mulFast hB2m (IBox.mem_invPos hA2m hA2)
      have hom := IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr2
      have hpos : (0 : ℝ) < (((IBox.ofInt 1).sub (((IBox.ofRat ((blk.2.2.2 : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
          ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (blk.2.2.1 : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos)).lo : ℝ) / (iScale : ℝ) :=
        div_pos (Int.cast_pos.mpr homr2) iScale_pos
      have hlt := lt_of_lt_of_le hpos hom.1
      have hsub_pos : 0 < 1 - ((907 / 5 : ℝ) * ((blk.2.2.2 : ℝ) * (trialMesh : ℝ))) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint blk.2.2.1 : ℝ)) := by
        convert hlt using 1; ring
      exact (div_lt_one hA2_r).mp (sub_pos.mp hsub_pos)
    have herr_mem := IBox.mem_mulFast hsc8 (mem_profSqPolyErrBox blk.2.2.1 blk.2.2.2 13 hA1 hA2 hD1 hD2 hD1sq hD2sq)
    have herr_nn : (0 : ℤ) ≤ (scale8.mulFast (profSqPolyErrBox blk.2.2.1 blk.2.2.2 13)).hi := by
      have hpnn : 0 ≤ profSqPolyErr blk.2.2.1 blk.2.2.2 13 :=
        (abs_nonneg _).trans (trialProfileValue_sq_poly_approx hW hB2_lt (j := blk.2.2.1) (by simp))
      have hnn : 0 ≤ 8 * ((trialMesh : ℝ) / (cNorm : ℝ)) * profSqPolyErr blk.2.2.1 blk.2.2.2 13 :=
        mul_nonneg (by have := trialMesh_pos; have := cNorm_pos; positivity) hpnn
      have h2 := hnn.trans herr_mem.2
      rw [le_div_iff₀ iScale_pos, zero_mul] at h2; exact_mod_cast h2
    refine mem_subBlockRawMoms (le_of_lt hab) hW (fun j hj => ?_)
      (PolyMem.scale (by simpa using IBox.mem_ofInt 8) (mem_normWeightLtCPolyBox blk.2.2.1 blk.2.2.2 13 hA1 hA2))
      herr_nn (fun j hj => ?_)
    · rw [Finset.mem_Ico] at hj
      rw [abs_le]; constructor <;>
        (have h1 : (A : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
         have h2 : (j : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ B)
         have h3 : (jc_sup : ℝ) ≤ (A : ℝ) + 1400 := by exact_mod_cast hjc_lo
         have h4 : (B : ℝ) ≤ (jc_sup : ℝ) + 1401 := by exact_mod_cast hjc_hi
         linarith)
    · rw [Finset.mem_Ico] at hj
      have hdist : |(j : ℝ) - (blk.2.2.1 : ℝ)| ≤ (blk.2.2.2 : ℝ) := by
        rw [abs_le]; constructor <;>
          (have h1 : (blk.1 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
           have h2 : (j : ℝ) + 1 ≤ (blk.2.1 : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ blk.2.1)
           have h3 : (blk.2.2.1 : ℝ) ≤ (blk.1 : ℝ) + (blk.2.2.2 : ℝ) := by exact_mod_cast hjl
           have h4 : (blk.2.1 : ℝ) ≤ (blk.2.2.1 : ℝ) + (blk.2.2.2 : ℝ) + 1 := by exact_mod_cast hjh
           linarith)
      have hpsq := trialProfileValue_sq_poly_approx (D := 13) hW hB2_lt hdist
      have hfeq : 8 * f j - evalPoly (polyScale 8 (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly blk.2.2.1 blk.2.2.2 13)))
            (((j : ℝ) - (blk.2.2.1 : ℝ)) / (blk.2.2.2 : ℝ)) =
          (8 * ((trialMesh : ℝ) / (cNorm : ℝ))) *
            ((trialProfileValue j : ℝ) ^ 2 - evalPoly (profSqPoly blk.2.2.1 blk.2.2.2 13)
              (((j : ℝ) - (blk.2.2.1 : ℝ)) / (blk.2.2.2 : ℝ))) := by
        rw [hf_lt j (by omega), evalPoly_polyScale, evalPoly_polyScale]; ring
      rw [hfeq, abs_mul, abs_of_pos (by have := trialMesh_pos; have := cNorm_pos; positivity)]
      exact (mul_le_mul_of_nonneg_left hpsq (by have := trialMesh_pos; have := cNorm_pos; positivity)).trans herr_mem.2
  -- Fold over subs
  have hfold_all : ∀ k (hk : k ≤ subs.length),
      let acc := (subs.take k).foldl (fun acc blk =>
        let pBox := polyScaleBox (IBox.ofInt 8) (normWeightLtCPolyBox blk.2.2.1 blk.2.2.2 13)
        let errF := (scale8.mulFast (profSqPolyErrBox blk.2.2.1 blk.2.2.2 13)).hi
        addIBoxLists acc (subBlockRawMoms blk.1 blk.2.1 blk.2.2.1 blk.2.2.2 jc_sup pBox errF))
        (List.replicate 36 (IBox.ofInt 0))
      acc.length = 36 ∧
      ∀ r < 36, (acc.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico A (if k = 0 then A else (subs.getD (k - 1) (0, 0, 0, 0)).2.1),
          (8 * f j) * (((j : ℝ) - (jc_sup : ℝ)) / 1400) ^ r) := by
    intro k
    induction k with
    | zero =>
        intro _; refine ⟨by simp, fun r hr => ?_⟩
        simp only [↓reduceIte, Finset.Ico_self, Finset.sum_empty, List.take_zero, List.foldl_nil]
        rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_replicate]
        simpa using IBox.mem_ofInt 0
    | succ k' ih =>
        intro hk
        have hrec := ih (by omega)
        have htake : subs.take (k' + 1) = subs.take k' ++ [subs.getD k' (0, 0, 0, 0)] := by
          rw [List.take_succ_eq_append_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hsm := hsub_mem k' (by omega)
        have hlen_sub : (subBlockRawMoms (subs.getD k' (0, 0, 0, 0)).1 (subs.getD k' (0, 0, 0, 0)).2.1
            (subs.getD k' (0, 0, 0, 0)).2.2.1 (subs.getD k' (0, 0, 0, 0)).2.2.2 jc_sup
            (polyScaleBox (IBox.ofInt 8) (normWeightLtCPolyBox (subs.getD k' (0, 0, 0, 0)).2.2.1 (subs.getD k' (0, 0, 0, 0)).2.2.2 13))
            (scale8.mulFast (profSqPolyErrBox (subs.getD k' (0, 0, 0, 0)).2.2.1 (subs.getD k' (0, 0, 0, 0)).2.2.2 13)).hi).length = 36 := by
          unfold subBlockRawMoms
          have : ∀ w N L, (collectSteppedMoms (IBox.ofRat (((subs.getD k' (0, 0, 0, 0)).2.2.1 : ℤ) - (jc_sup : ℤ)) 1400)
              (IBox.ofRat ((subs.getD k' (0, 0, 0, 0)).2.2.2 : ℤ) 1400) w N L).length = N := by
            intro w N; induction N with
            | zero => intro L; rfl
            | succ n ihn => intro L; simp [collectSteppedMoms, ihn]
          exact this _ 36 _
        have hadd := mem_addIBoxLists hrec.1 hlen_sub hrec.2 hsm.2.2
        refine ⟨hadd.1, fun r hr => ?_⟩
        have hprev_eq : (if k' = 0 then A else (subs.getD (k' - 1) (0, 0, 0, 0)).2.1) = (subs.getD k' (0, 0, 0, 0)).1 := by
          by_cases hk0 : k' = 0
          · subst hk0; exact hstart.symm
          · simp only [hk0, ↓reduceIte]
            have hch := beq_iff_eq.mp (List.all_eq_true.mp hlink (k' - 1) (List.mem_range.mpr (by omega)))
            have h1 : k' - 1 + 1 = k' := by omega
            rwa [h1] at hch
        have hsum_eq : (∑ j ∈ Finset.Ico A (if k' = 0 then A else (subs.getD (k' - 1) (0, 0, 0, 0)).2.1),
              (8 * f j) * (((j : ℝ) - (jc_sup : ℝ)) / 1400) ^ r) +
            (∑ j ∈ Finset.Ico (subs.getD k' (0, 0, 0, 0)).1 (subs.getD k' (0, 0, 0, 0)).2.1,
              (8 * f j) * (((j : ℝ) - (jc_sup : ℝ)) / 1400) ^ r) =
            ∑ j ∈ Finset.Ico A (subs.getD k' (0, 0, 0, 0)).2.1,
              (8 * f j) * (((j : ℝ) - (jc_sup : ℝ)) / 1400) ^ r := by
          rw [hprev_eq]
          have hgb := of_decide_eq_true (List.all_eq_true.mp hgeom (subs.getD k' (0, 0, 0, 0))
            (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
          exact Finset.sum_Ico_consecutive _ hsm.1 (le_of_lt hgb.1)
        have h2 := hadd.2 r hr
        rw [hsum_eq] at h2
        simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using h2
  have hfull := hfold_all subs.length le_rfl
  rw [List.take_length] at hfull
  have hne0 : subs.length ≠ 0 := by omega
  simp only [hne0, ↓reduceIte, hend] at hfull
  intro r hr
  have hok_r := of_decide_eq_true (List.all_eq_true.mp hcmp r (List.mem_range.mpr hr))
  have hm := hfull.2 r hr
  exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.1) iScale_pos.le).trans hm.1,
    hm.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hok_r.2) iScale_pos.le)⟩

/-- Certified membership of all 15 shared `W = 1400` raw-moment blocks covering `[0, 35265)`. -/
theorem mem_pCommonBlocks15 {f : ℕ → ℝ}
    (hf_lt : ∀ j < 35265, f j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2) :
    ∀ blk ∈ pCommonBlocks15,
      blk.1 ≤ blk.2.1 ∧ blk.2.2.1 ≤ blk.1 + 1400 ∧ blk.2.1 ≤ blk.2.2.1 + 1401 ∧
      blk.2.2.2.length = 36 ∧
      ∀ r < 36, (blk.2.2.2.getD r (IBox.ofInt 0)).mem
        (∑ j ∈ Finset.Ico blk.1 blk.2.1, (8 * f j) * (((j : ℝ) - (blk.2.2.1 : ℝ)) / 1400) ^ r) := by
  intro blk hblk
  simp only [pCommonBlocks15, List.mem_cons, List.not_mem_nil, or_false] at hblk
  rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_0 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_1 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_2 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_3 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_4 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_5 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_6 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_7 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_8 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_9 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_10 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_11 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_12 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_13 hf_lt⟩
  · exact ⟨by decide, by decide, by decide, by decide, mem_pCommonSB_of_check pCommonSB_ok_14 hf_lt⟩

/-- Compute `[1, u, u^2/2!, ..., u^(Nt-1)/(Nt-1)!]` for a `CBox` `u`. -/
def evalCBasisAux (u : CBox) : ℕ → ℕ → CBox → List CBox
  | 0, _, _ => []
  | rem + 1, k, cur => cur :: evalCBasisAux u rem (k + 1)
      ((cur.mulFast u).mulIBox (IBox.ofRat 1 ((k + 1 : ℕ) : ℤ)))

def evalCBasis (u : CBox) (Nt : ℕ) : List CBox :=
  evalCBasisAux u Nt 0 (CBox.ofIBox (IBox.ofInt 1))

lemma mem_evalCBasis {u : ℂ} {uB : CBox} (hu : uB.mem u) (Nt : ℕ) :
    (evalCBasis uB Nt).length = Nt ∧
    ∀ k (hk : k < Nt), ((evalCBasis uB Nt).getD k (CBox.ofIBox (IBox.ofInt 0))).mem
      (u ^ k / (Nat.factorial k : ℂ)) := by
  have haux : ∀ rem k (curB : CBox), curB.mem (u ^ k / (Nat.factorial k : ℂ)) →
      (evalCBasisAux uB rem k curB).length = rem ∧
      ∀ i < rem, ((evalCBasisAux uB rem k curB).getD i (CBox.ofIBox (IBox.ofInt 0))).mem
        (u ^ (k + i) / (Nat.factorial (k + i) : ℂ)) := by
    intro rem
    induction rem with
    | zero => intro k curB _; exact ⟨rfl, fun i hi => by omega⟩
    | succ rem' ih =>
        intro k curB hcur
        have hnext : (CBox.mulIBox (IBox.ofRat 1 ((k : ℤ) + 1)) (curB.mulFast uB)).mem
            (u ^ (k + 1) / (Nat.factorial (k + 1) : ℂ)) := by
          have h1 := CBox.mem_mulIBox
            (IBox.mem_ofRat 1 (by positivity : (0 : ℤ) < (k : ℤ) + 1))
            (CBox.mem_mulFast hcur hu)
          convert h1 using 1
          rw [pow_succ, Nat.factorial_succ]
          push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]
          try ring
        have hrec := ih (k + 1) _ hnext
        refine ⟨by simp [evalCBasisAux, hrec.1], fun i hi => ?_⟩
        cases i with
        | zero => simpa [evalCBasisAux] using hcur
        | succ i' =>
            have h1 := hrec.2 i' (by omega)
            have heq : k + 1 + i' = k + (i' + 1) := by omega
            simpa [evalCBasisAux, heq] using h1
  simpa [evalCBasis] using haux Nt 0 (CBox.ofIBox (IBox.ofInt 1)) (by simpa using CBox.mem_ofIBox (IBox.mem_ofInt 1))

/-- Dot product of a real moment list `moms` with complex basis `basis`, multiplied by `z_jc` and widened by `err`. -/
def evalBlockFromBasis (z_jc : CBox) (moms : List IBox) (basis : List CBox) (err : ℤ) : CBox :=
  let dot := (List.zipWith (fun b m => b.mulIBox m) basis moms).foldl CBox.add (CBox.ofIBox (IBox.ofInt 0))
  (z_jc.mulFast dot).widen err

lemma mem_evalBlockFromBasis {a b jc W Nt : ℕ} (hW : 0 < W)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    {g : ℕ → ℝ} {w : ℂ} {z_jc : CBox} (hz : z_jc.mem (Complex.exp (w * (jc : ℂ))))
    {basis : List CBox} (hblen : basis.length = Nt)
    (hbasis : ∀ n < Nt, (basis.getD n (CBox.ofIBox (IBox.ofInt 0))).mem
      ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)))
    {moms : List IBox} (hmlen : Nt ≤ moms.length)
    (hmoms : ∀ n < Nt, (moms.getD n (IBox.ofInt 0)).mem
      (∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n))
    {err : ℤ}
    (herr : Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |g j|) *
      ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
      (err : ℝ) / (iScale : ℝ)) :
    (evalBlockFromBasis z_jc moms basis err).mem
      (∑ j ∈ Finset.Ico a b, (g j : ℂ) * Complex.exp (w * (j : ℂ))) := by
  have hzip : ∀ (bs : List CBox) (ms : List IBox) (k : ℕ),
      bs.length = k → k ≤ ms.length →
      ∀ (fB : ℕ → ℂ) (fM : ℕ → ℝ),
      (∀ i < k, (bs.getD i (CBox.ofIBox (IBox.ofInt 0))).mem (fB i)) →
      (∀ i < k, (ms.getD i (IBox.ofInt 0)).mem (fM i)) →
      ((List.zipWith (fun b m => b.mulIBox m) bs ms).foldl CBox.add (CBox.ofIBox (IBox.ofInt 0))).mem
        (∑ i ∈ Finset.range k, fB i * (fM i : ℂ)) := by
    intro bs ms k
    induction k generalizing bs ms with
    | zero =>
        intro hbs _ _ _ _ _
        cases bs with
        | nil => simpa using CBox.mem_ofIBox (IBox.mem_ofInt 0)
        | cons _ _ => simp at hbs
    | succ k' ih =>
        intro hbs hms fB fM hB hM
        cases bs with
        | nil => simp at hbs
        | cons b bt =>
            cases ms with
            | nil => simp at hms
            | cons m mt =>
                have hfold_shift : ∀ (L : List CBox) (init : CBox) (z₀ zL : ℂ),
                    init.mem z₀ → (L.foldl CBox.add (CBox.ofIBox (IBox.ofInt 0))).mem zL →
                    (L.foldl CBox.add init).mem (z₀ + zL) := by
                  intro L
                  induction L with
                  | nil =>
                      intro init z₀ zL hi h0
                      have hz0 : zL = 0 := by
                        have h := h0
                        simp only [List.foldl_nil, CBox.mem, CBox.ofIBox, IBox.mem, IBox.ofInt] at h
                        have hre : zL.re = 0 := le_antisymm (by simpa using h.1.2) (by simpa using h.1.1)
                        have him : zL.im = 0 := le_antisymm (by simpa using h.2.2) (by simpa using h.2.1)
                        exact Complex.ext hre him
                      simpa [hz0] using hi
                  | cons x xs ihL =>
                      intro init z₀ zL hi h0
                      simp only [List.foldl_cons] at h0 ⊢
                      have hzero : (CBox.ofIBox (IBox.ofInt 0)).add x = x := by
                        cases x with | mk xr xi => cases xr; cases xi; simp [CBox.add, CBox.ofIBox, IBox.add, IBox.ofInt]
                      rw [hzero] at h0
                      -- Use general foldl additivity
                      have hshift_gen : ∀ (ys : List CBox) (a₁ a₂ : CBox) (v₁ v₂ : ℂ),
                          a₁.mem v₁ → (ys.foldl CBox.add a₂).mem v₂ →
                          (ys.foldl CBox.add (a₁.add a₂)).mem (v₁ + v₂) := by
                        intro ys
                        induction ys with
                        | nil => intro a₁ a₂ v₁ v₂ h1 h2; exact CBox.mem_add h1 h2
                        | cons y yt ihys =>
                            intro a₁ a₂ v₁ v₂ h1 h2
                            simp only [List.foldl_cons] at h2 ⊢
                            have hassoc : (a₁.add a₂).add y = a₁.add (a₂.add y) := by
                              cases a₁ with | mk r1 i1 => cases a₂ with | mk r2 i2 => cases y with | mk r3 i3 =>
                                cases r1; cases i1; cases r2; cases i2; cases r3; cases i3
                                simp [CBox.add, IBox.add, add_assoc]
                            rw [hassoc]; exact ihys a₁ (a₂.add y) v₁ v₂ h1 h2
                      exact hshift_gen xs init x z₀ zL hi h0
                have hrec := ih bt mt (by simpa using hbs) (by simpa using hms)
                  (fun i => fB (i + 1)) (fun i => fM (i + 1))
                  (fun i hi => by simpa using hB (i + 1) (by omega))
                  (fun i hi => by simpa using hM (i + 1) (by omega))
                have hhead := CBox.mem_mulIBox (hM 0 (by omega)) (hB 0 (by omega))
                rw [mul_comm] at hhead
                have htot := hfold_shift (List.zipWith (fun b m => b.mulIBox m) bt mt)
                  ((CBox.ofIBox (IBox.ofInt 0)).add (b.mulIBox m)) (fB 0 * (fM 0 : ℂ))
                  (∑ i ∈ Finset.range k', fB (i + 1) * (fM (i + 1) : ℂ))
                  (by simpa [CBox.add, CBox.ofIBox, IBox.add, IBox.ofInt] using hhead) hrec
                rw [Finset.sum_range_succ']
                simpa [List.zipWith, List.foldl_cons, add_comm] using htot
  have hdot := hzip basis moms Nt hblen hmlen
    (fun n => (w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ))
    (fun n => ∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n)
    hbasis hmoms
  have hmul := CBox.mem_mulFast hz hdot
  have happrox : Complex.exp (w * (jc : ℂ)) *
      (∑ n ∈ Finset.range Nt, (w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ) *
        ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ)) =
      ∑ j ∈ Finset.Ico a b, (g j : ℂ) *
        (Complex.exp (w * (jc : ℂ)) * ∑ n ∈ Finset.range Nt, (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n / (Nat.factorial n : ℂ)) := by
    rw [Finset.mul_sum]
    trans ∑ n ∈ Finset.range Nt, ∑ j ∈ Finset.Ico a b,
        Complex.exp (w * (jc : ℂ)) * ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ) *
          ((g j : ℂ) * ((((j : ℝ) - (jc : ℝ)) / (W : ℝ)) : ℂ) ^ n))
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have hWne : ((W : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hW)
      have hdiv : (w * (W : ℂ)) ^ n * ((((j : ℝ) - (jc : ℝ)) / (W : ℝ)) : ℂ) ^ n =
          (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n := by
        rw [← mul_pow]; congr 1; push_cast; field_simp [hWne]
      calc Complex.exp (w * (jc : ℂ)) * ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ) *
              ((g j : ℂ) * ((((j : ℝ) - (jc : ℝ)) / (W : ℝ)) : ℂ) ^ n))
          = (g j : ℂ) * (Complex.exp (w * (jc : ℂ)) *
              (((w * (W : ℂ)) ^ n * ((((j : ℝ) - (jc : ℝ)) / (W : ℝ)) : ℂ) ^ n) / (Nat.factorial n : ℂ))) := by ring
        _ = (g j : ℂ) * (Complex.exp (w * (jc : ℂ)) *
              ((w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n / (Nat.factorial n : ℂ))) := by rw [hdiv]
  rw [happrox] at hmul
  have hdiff : ‖(∑ j ∈ Finset.Ico a b, (g j : ℂ) * Complex.exp (w * (j : ℂ))) -
      (∑ j ∈ Finset.Ico a b, (g j : ℂ) *
        (Complex.exp (w * (jc : ℂ)) * ∑ n ∈ Finset.range Nt, (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n / (Nat.factorial n : ℂ)))‖ ≤
      (err : ℝ) / (iScale : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.Ico a b, _‖
        ≤ ∑ j ∈ Finset.Ico a b, ‖(g j : ℂ) * Complex.exp (w * (jc : ℂ)) *
            (Complex.exp (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) -
              ∑ n ∈ Finset.range Nt, (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n / (Nat.factorial n : ℂ))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => le_of_eq ?_))
          congr 1
          have hexp : Complex.exp (w * (j : ℂ)) = Complex.exp (w * (jc : ℂ)) * Complex.exp (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp]; ring
      _ ≤ ∑ j ∈ Finset.Ico a b, |g j| * Real.exp (w.re * (jc : ℝ)) *
            ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hre : (w * (jc : ℂ)).re = w.re * (jc : ℝ) := by simp
          rw [hre]
          have hnorm : ‖w * (((j : ℝ) - (jc : ℝ)) : ℂ)‖ ≤ ‖w‖ * (W : ℝ) := by
            rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hdist j hj) (norm_nonneg w)
          have htay := complex_exp_sub_sum_le hnorm Nt
          exact mul_le_mul_of_nonneg_left htay (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
      _ = Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |g j|) *
            ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ (err : ℝ) / (iScale : ℝ) := herr
  exact CBox.mem_widen hmul hdiff

/-- Frequency-dependent Taylor remainder upper bound for `W = 1400`, `Nt = 24`:
encloses `(‖w_m‖ * 1400)^24 / 24! * exp(‖w_m‖ * 1400)`. -/
def jRemBox1400 (m : ℕ) : IBox :=
  let uRe := IBox.ofRat (7 * 1400) 20000
  let uIm := (IBox.pi.mulFast (IBox.ofRat (2 * 1400 * (m : ℤ)) (jM : ℤ)))
  let uHi := uRe.add uIm
  let expU := uHi.expHalve 13
  ((uHi.pow 24).mulFast (IBox.ofRat 1 620448401733239439360000)).mulFast expU

/-- Evaluate degrees `e = 0..12` of a single `W = 1400` `P`-block using `stepLinearMoms`. -/
def evalPBlockDegsAux (basis : List CBox) (z_jc : CBox) (remBox expNeg cBox dBox : IBox) :
    ℕ → List IBox → List CBox
  | 0, _ => []
  | rem + 1, moms =>
      let m0 := moms.getD 0 (IBox.ofInt 0)
      let err := ((remBox.mulFast expNeg).mulFast (IBox.mk 0 m0.absHi)).hi
      evalBlockFromBasis z_jc moms basis err ::
        evalPBlockDegsAux basis z_jc remBox expNeg cBox dBox rem (stepLinearMoms cBox dBox moms)

def addCBoxLists : List CBox → List CBox → List CBox
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x.add y :: addCBoxLists xs ys

/-- Accumulate `8 * P_e(z_m)` (`e = 0..12`) across a list of `W = 1400` raw-moment blocks. -/
def evalPBlocksFold (m : ℕ) (blocks : List (ℕ × ℕ × ℕ × List IBox)) (init : List CBox) : List CBox :=
  let uBox := expArgNegBox jM m 1400 jSigmaNum jSigmaDen
  let basis := evalCBasis uBox 24
  let remBox := jRemBox1400 m
  let dBox := IBox.ofRat (1400 * 2742997) 258046918656
  blocks.foldl (fun acc blk =>
    let jc := blk.2.2.1
    let moms := blk.2.2.2
    let z_jc := CBox.expNegRoot jM m jc 14 8 jSigmaNum jSigmaDen
    let expNeg := (IBox.ofRat (-7 * (jc : ℤ)) 20000).expHalve 14
    let cBox := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
    addCBoxLists acc (evalPBlockDegsAux basis z_jc remBox expNeg cBox dBox 13 moms)) init

end TrialJCertPEngine

end PrimeGap186
