import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertRadialMR1
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertRadialSK

set_option Elab.async false

open scoped BigOperators
open Real

namespace PrimeGap186

section TrialJCertRadialMR3

/-! ### Hoisted `shellPolyTruncBoxMR` -/

private def mr30LinMul (u0 u1 : ℤ × ℤ) (p : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  let s0 := p.map (fun x => mr30Mul x u0)
  let s1 := mr30Zero :: p.map (fun x => mr30Mul x u1)
  List.zipWith mr30Add (s0 ++ [mr30Zero]) s1

private lemma mr30LinMul_mem {u0 u1 : ℤ × ℤ} {u0R u1R : ℝ} {p : List (ℤ × ℤ)} {pR : List ℝ}
    (hu0 : mr30Mem u0 u0R) (hu1 : mr30Mem u1 u1R) (hp : ListMR30 p pR) :
    ∃ rR : List ℝ, ListMR30 (mr30LinMul u0 u1 p) rR ∧
      ∀ x, evalPoly rR x = evalPoly pR x * (u0R + u1R * x) := by
  rcases hp with ⟨hpL, hpM⟩
  set s0R := pR.map (· * u0R)
  set s1R := (0 : ℝ) :: pR.map (· * u1R)
  refine ⟨List.zipWith (· + ·) (s0R ++ [0]) s1R, ?_, fun x => ?_⟩
  · refine ⟨by simp [mr30LinMul, s0R, s1R, hpL], fun i hi => ?_⟩
    have hi' : i < p.length + 1 := by simpa [mr30LinMul] using hi
    simp only [mr30LinMul, List.getElem_zipWith]
    apply mr30Add_mem
    · by_cases hlt : i < p.length
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
        rw [List.getElem_append_left (by simp [s0R, ← hpL, hlt])]
        simp only [s0R, List.getElem_map]
        exact mr30Mul_mem (hpM i hlt) hu0
      · have heq : i = p.length := by omega
        subst heq
        rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp [s0R, hpL])]
        simp [mr30Mem_zero]
    · cases i with
      | zero => simp [s1R, mr30Mem_zero]
      | succ i =>
          simp only [s1R, List.getElem_cons_succ, List.getElem_map]
          exact mr30Mul_mem (hpM i (by omega)) hu1
  · rw [evalPoly_eq_sum_mr, evalPoly_eq_sum_mr]
    have hlen : (List.zipWith (· + ·) (s0R ++ [0]) s1R).length = pR.length + 1 := by
      simp [s0R, s1R]
    rw [hlen]
    have h1 : ∑ k ∈ Finset.range (pR.length + 1),
        ((List.zipWith (· + ·) (s0R ++ [0]) s1R).getD k 0) * x ^ k =
        (∑ k ∈ Finset.range (pR.length + 1), ((s0R ++ [0]).getD k 0) * x ^ k) +
        (∑ k ∈ Finset.range (pR.length + 1), (s1R.getD k 0) * x ^ k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk'), List.getElem_zipWith,
          List.getD_eq_getElem _ _ (by simp [s0R]; omega),
          List.getD_eq_getElem _ _ (by simp [s1R]; omega)]
      ring
    rw [h1]
    have hA : ∑ k ∈ Finset.range (pR.length + 1), ((s0R ++ [0]).getD k 0) * x ^ k =
        (∑ k ∈ Finset.range pR.length, (pR.getD k 0) * x ^ k) * u0R := by
      rw [Finset.sum_range_succ, Finset.sum_mul]
      have hlast : (s0R ++ [0]).getD pR.length 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [s0R]), List.getElem_append_right (by simp [s0R])]
        simp [s0R]
      rw [hlast, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [List.getD_eq_getElem _ _ (by simp [s0R]; omega), List.getElem_append_left (by simp [s0R, hk']),
          List.getD_eq_getElem _ _ hk']
      simp only [s0R, List.getElem_map]; ring
    have hB : ∑ k ∈ Finset.range (pR.length + 1), (s1R.getD k 0) * x ^ k =
        (∑ k ∈ Finset.range pR.length, (pR.getD k 0) * x ^ k) * (u1R * x) := by
      rw [Finset.sum_range_succ', Finset.sum_mul]
      simp only [s1R, List.getD_cons_zero, List.getD_cons_succ, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getElem_map,
          List.getD_eq_getElem _ _ hk', pow_succ]
      ring
    rw [hA, hB]; ring

private def uPowTableMRAux (u0 u1 : ℤ × ℤ) : ℕ → List (ℤ × ℤ) → List (List (ℤ × ℤ))
  | 0, _ => []
  | n + 1, cur => cur :: uPowTableMRAux u0 u1 n (mr30LinMul u0 u1 cur)

private lemma uPowTableMRAux_getD {u0 u1 : ℤ × ℤ} {u0R u1R : ℝ}
    (hu0 : mr30Mem u0 u0R) (hu1 : mr30Mem u1 u1R) :
    ∀ (n a : ℕ) (cur : List (ℤ × ℤ)) (curR : List ℝ), ListMR30 cur curR → a < n →
      ∃ pR : List ℝ, ListMR30 ((uPowTableMRAux u0 u1 n cur).getD a []) pR ∧
        ∀ x, evalPoly pR x = evalPoly curR x * (u0R + u1R * x) ^ a
  | 0, _, _, _, _, h => by omega
  | n + 1, 0, cur, curR, hcur, _ => ⟨curR, hcur, fun x => by simp⟩
  | n + 1, a + 1, cur, curR, hcur, h => by
      simp only [uPowTableMRAux, List.getD_cons_succ]
      rcases mr30LinMul_mem hu0 hu1 hcur with ⟨nextR, hnext, hev⟩
      rcases uPowTableMRAux_getD hu0 hu1 n a (mr30LinMul u0 u1 cur) nextR hnext (by omega) with ⟨pR, hpR, hpEv⟩
      exact ⟨pR, hpR, fun x => by rw [hpEv x, hev x, pow_succ']; ring⟩

private lemma foldl_congr_mem_sk {α β : Type*} (l : List β) (f g : α → β → α)
    (h : ∀ a b, b ∈ l → f a b = g a b) (init : α) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [h init x (List.mem_cons_self ..)]
      exact ih (fun a b hb => h a b (List.mem_cons_of_mem x hb)) _

private def shellKernelPolyMRFast (s : Fin 11) (uPows : List (List (ℤ × ℤ)))
    (mpDiffs : List (List (ℤ × ℤ))) (L : ℕ) : List (ℤ × ℤ) × ℤ :=
  (List.range 7).foldl (fun st a =>
    let coeffs := (List.range 13).map (fun q => shellKernelCoeffFast s a q)
    if coeffs.all (fun c => c == 0) then st
    else
      let qSum := (List.range L).map (fun d =>
        mr30IntDot10 coeffs (mpDiffs.map (fun p => p.getD d mr30Zero)))
      let prod := mr30PolyMulTrunc L (uPows.getD a []) qSum
      (mr30PolyAdd st.1 prod.1, st.2 + prod.2)) (List.replicate L mr30Zero, 0)

private def shellKernelErrAccFast (s : Fin 11) (bm : IBox30) (errs : ℕ → ℤ) : IBox30 :=
  (List.range 7).foldl (fun acc k =>
    let inner := (List.range 13).foldl (fun acc2 q =>
      let c := shellKernelCoeffFast s k q
      let cAbs : ℤ := if c < 0 then -c else c
      acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errs q)))) (IBox30.ofInt 0)
    acc.add ((bm.pow k).mulFast inner)) (IBox30.ofInt 0)

private def shellKernelPolyMR (s : Fin 11) (uPows : List (List (ℤ × ℤ)))
    (mpDiffs : List (List (ℤ × ℤ))) (L : ℕ) : List (ℤ × ℤ) × ℤ :=
  (List.range 7).foldl (fun st a =>
    let coeffs := (List.range 13).map (fun q => shellKernelCoeff s a q)
    if coeffs.all (fun c => c == 0) then st
    else
      let qSum := (List.range L).map (fun d =>
        mr30IntDot10 coeffs (mpDiffs.map (fun p => p.getD d mr30Zero)))
      let prod := mr30PolyMulTrunc L (uPows.getD a []) qSum
      (mr30PolyAdd st.1 prod.1, st.2 + prod.2)) (List.replicate L mr30Zero, 0)

private lemma shellKernelPolyMRFast_eq (s : Fin 11) (uPows : List (List (ℤ × ℤ)))
    (mpDiffs : List (List (ℤ × ℤ))) (L : ℕ) :
    shellKernelPolyMRFast s uPows mpDiffs L = shellKernelPolyMR s uPows mpDiffs L := by
  unfold shellKernelPolyMRFast shellKernelPolyMR
  refine foldl_congr_mem_sk (List.range 7) _ _ (fun st a ha => ?_) _
  have ha' := List.mem_range.mp ha
  have hc : (List.range 13).map (fun q => shellKernelCoeffFast s a q) =
      (List.range 13).map (fun q => shellKernelCoeff s a q) :=
    List.map_congr_left (fun q hq => shellKernelCoeffFast_eq s ha' (List.mem_range.mp hq))
  dsimp only; rw [hc]

private lemma shellKernelErrAccFast_eq (s : Fin 11) (bm : IBox30) (errs : ℕ → ℤ) :
    shellKernelErrAccFast s bm errs = shellKernelErrAcc s bm errs := by
  unfold shellKernelErrAccFast shellKernelErrAcc
  refine foldl_congr_mem_sk (List.range 7) _ _ (fun acc k hk => ?_) _
  have hk' := List.mem_range.mp hk
  dsimp only
  refine congrArg (fun x => acc.add ((bm.pow k).mulFast x)) ?_
  refine foldl_congr_mem_sk (List.range 13) _ _ (fun acc2 q hq => ?_) _
  rw [shellKernelCoeffFast_eq s hk' (List.mem_range.mp hq)]

private def shellPolyTruncBoxDataMRCore (uPows : List (List (ℤ × ℤ)))
    (mpDiffs : List (List (ℤ × ℤ) × ℤ)) (bm : IBox30) (L : ℕ) : List (List IBox × ℤ × ℤ) :=
  let mpDiffPolys := mpDiffs.map Prod.fst
  (List.finRange 11).map (fun s =>
    let res := shellKernelPolyMRFast s uPows mpDiffPolys L
    let pBox := res.1.map mr30ToIBox
    let err := IBox30.errToIBox ((shellKernelErrAccFast s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi + res.2)
    let kMax := (pBox.map IBox.absHi).sum + err
    (pBox, err, kMax))

private lemma shellPolyTruncBoxDataMRCore_getD (uPows : List (List (ℤ × ℤ)))
    (mpDiffs : List (List (ℤ × ℤ) × ℤ)) (bm : IBox30) (L : ℕ) (s : Fin 11) :
    (shellPolyTruncBoxDataMRCore uPows mpDiffs bm L).getD s.1 ([], 0, 0) =
      let res := shellKernelPolyMR s uPows (mpDiffs.map Prod.fst) L
      let pBox := res.1.map mr30ToIBox
      let err := IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi + res.2)
      (pBox, err, (pBox.map IBox.absHi).sum + err) := by
  unfold shellPolyTruncBoxDataMRCore
  rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_finRange]
  cases s
  dsimp only
  rw [shellKernelPolyMRFast_eq, shellKernelErrAccFast_eq]; rfl

def shellPolyTruncBoxDataMR (shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L : ℕ) :
    List (List IBox × ℤ × ℤ) :=
  let bList := mpRadialEvalMRList shId tagB idxB B_sh rc W_r L
  let aList := mpRadialEvalMRList shId tagA idxA A_sh rc W_r L
  let mpDiffs : List (List (ℤ × ℤ) × ℤ) :=
    (List.range 13).map (fun q =>
      let bRes := bList.getD q ([], 0)
      let aRes := aList.getD q ([], 0)
      (mr30PolySub bRes.1 aRes.1, bRes.2 + aRes.2))
  let u0 := ibox30ToMR (IBox30.ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656))
  let u1 := ibox30ToMR (IBox30.ofRat ((W_r : ℤ) * 2742997) 258046918656)
  let uPows := uPowTableMRAux u0 u1 7 [mr30One]
  let uA := IBox30.ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let uB := IBox30.ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let bm : IBox30 := ⟨0, intMaxFast uA.absHi uB.absHi⟩
  shellPolyTruncBoxDataMRCore uPows mpDiffs bm L

lemma shellPolyTruncBoxDataMR_len (shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L : ℕ) :
    (shellPolyTruncBoxDataMR shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).length = 11 := by
  simp [shellPolyTruncBoxDataMR, shellPolyTruncBoxDataMRCore]

private lemma shellKernelPolyMR_mem (s : Fin 11) {rc W_r L : ℕ} (hW_r : 0 < W_r)
    {uPows : List (List (ℤ × ℤ))} {mpDiffPolys : List (List (ℤ × ℤ))} {mpDiffR : ℕ → List ℝ}
    (huPows : ∀ a < 7, ∃ uR : List ℝ, ListMR30 (uPows.getD a []) uR ∧
      ∀ r : ℕ, evalPoly uR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) = (radialU r - (trialMesh : ℝ) / 2) ^ a)
    (hmpLen : mpDiffPolys.length = 13)
    (hmp : ∀ q < 13, (mpDiffPolys.getD q []).length = L ∧ ListMR30 (mpDiffPolys.getD q []) (mpDiffR q)) :
    let res := shellKernelPolyMR s uPows mpDiffPolys L
    res.1.length = L ∧ 0 ≤ res.2 ∧
    ∃ pR : List ℝ, ListMR30 res.1 pR ∧
      ∀ r : ℕ, |((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)| ≤ 1 →
        |(∑ a ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ a *
            ∑ q ∈ Finset.range 13, ((shellKernelCoeff s a q : ℝ) / 10000000000) *
              evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
          evalPoly pR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤ (res.2 : ℝ) / (iScale30 : ℝ) := by
  have haux : ∀ n ≤ 7,
      let res := (List.range n).foldl (fun st a =>
        let coeffs := (List.range 13).map (fun q => shellKernelCoeff s a q)
        if coeffs.all (fun c => c == 0) then st
        else
          let qSum := (List.range L).map (fun d =>
            mr30IntDot10 coeffs (mpDiffPolys.map (fun p => p.getD d mr30Zero)))
          let prod := mr30PolyMulTrunc L (uPows.getD a []) qSum
          (mr30PolyAdd st.1 prod.1, st.2 + prod.2)) (List.replicate L mr30Zero, 0)
      res.1.length = L ∧ 0 ≤ res.2 ∧
      ∃ pR : List ℝ, ListMR30 res.1 pR ∧
        ∀ r : ℕ, |((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)| ≤ 1 →
          |(∑ a ∈ Finset.range n, (radialU r - (trialMesh : ℝ) / 2) ^ a *
              ∑ q ∈ Finset.range 13, ((shellKernelCoeff s a q : ℝ) / 10000000000) *
                evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
            evalPoly pR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤ (res.2 : ℝ) / (iScale30 : ℝ) := by
    intro n hn
    induction n with
    | zero =>
        refine ⟨by simp, le_rfl, List.replicate L 0, ⟨by simp, fun i hi => by simp [mr30Mem_zero]⟩, fun r _ => ?_⟩
        simp [evalPoly_replicate_zero]
    | succ n ih =>
        rcases ih (by omega) with ⟨hL1, he1, pR1, hpR1, happ1⟩
        dsimp only
        rw [@List.range_succ n, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := (List.range n).foldl (fun st a =>
          let coeffs := (List.range 13).map (fun q => shellKernelCoeff s a q)
          if coeffs.all (fun c => c == 0) then st
          else
            let qSum := (List.range L).map (fun d =>
              mr30IntDot10 coeffs (mpDiffPolys.map (fun p => p.getD d mr30Zero)))
            let prod := mr30PolyMulTrunc L (uPows.getD a []) qSum
            (mr30PolyAdd st.1 prod.1, st.2 + prod.2)) (List.replicate L mr30Zero, 0)
        set coeffs := (List.range 13).map (fun q => shellKernelCoeff s n q)
        by_cases hall : coeffs.all (fun c => c == 0) = true
        · simp only [hall, ↓reduceIte]
          refine ⟨hL1, he1, pR1, hpR1, fun r hv => ?_⟩
          rw [Finset.sum_range_succ]
          have hzero : ∑ q ∈ Finset.range 13, ((shellKernelCoeff s n q : ℝ) / 10000000000) *
              evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun q hq => ?_
            have hq' := Finset.mem_range.mp hq
            have hmem : shellKernelCoeff s n q ∈ coeffs :=
              List.mem_map.mpr ⟨q, List.mem_range.mpr hq', rfl⟩
            have hc0 : shellKernelCoeff s n q = 0 := beq_iff_eq.mp (List.all_eq_true.mp hall _ hmem)
            simp [hc0]
          rw [hzero, mul_zero, add_zero]
          exact happ1 r hv
        · simp only [hall, Bool.false_eq_true, ↓reduceIte]
          set qSum := (List.range L).map (fun d =>
            mr30IntDot10 coeffs (mpDiffPolys.map (fun p => p.getD d mr30Zero)))
          set qSumR : List ℝ := (List.range L).map (fun d =>
            ∑ q ∈ Finset.range 13, ((shellKernelCoeff s n q : ℝ) / 10000000000) * ((mpDiffR q).getD d 0))
          have hqSumMR : ListMR30 qSum qSumR := by
            refine ⟨by simp [qSum, qSumR], fun d hd => ?_⟩
            have hdL : d < L := by simpa [qSum] using hd
            simp only [qSum, qSumR, List.getElem_map, List.getElem_range]
            have hdot := mr30IntDot10_mem (cs := coeffs) (xs := mpDiffPolys.map (fun p => p.getD d mr30Zero))
              (f := fun q => (mpDiffR q).getD d 0) (n := 13) (by simp [coeffs]) (by simp [hmpLen])
              (fun q hq => by
                rw [List.getD_eq_getElem _ _ (by simp [hmpLen, hq]), List.getElem_map]
                have hq' := hmp q hq
                have hget : mpDiffPolys[q]'(by omega) = mpDiffPolys.getD q [] := by
                  rw [List.getD_eq_getElem _ _ (by omega)]
                rw [hget]
                exact hq'.2.getD_mem (by omega))
            convert hdot using 1
            refine Finset.sum_congr rfl fun q hq => ?_
            have hq' := Finset.mem_range.mp hq
            have hcget : coeffs.getD q 0 = shellKernelCoeff s n q := by
              dsimp [coeffs]
              rw [List.getD_eq_getElem _ _ (by simp [hq']), List.getElem_map, List.getElem_range]
            rw [hcget]
          have hqSumEv : ∀ x, evalPoly qSumR x =
              ∑ q ∈ Finset.range 13, ((shellKernelCoeff s n q : ℝ) / 10000000000) * evalPoly (mpDiffR q) x := by
            intro x
            rw [evalPoly_eq_sum_mr]
            have hqlen : qSumR.length = L := by simp [qSumR]
            rw [hqlen]
            have h1 : ∑ d ∈ Finset.range L, (qSumR.getD d 0) * x ^ d =
                ∑ d ∈ Finset.range L, ∑ q ∈ Finset.range 13,
                  ((shellKernelCoeff s n q : ℝ) / 10000000000) * ((mpDiffR q).getD d 0 * x ^ d) := by
              refine Finset.sum_congr rfl fun d hd => ?_
              have hdL := Finset.mem_range.mp hd
              have hget : qSumR.getD d 0 = ∑ q ∈ Finset.range 13,
                  ((shellKernelCoeff s n q : ℝ) / 10000000000) * ((mpDiffR q).getD d 0) := by
                dsimp [qSumR]
                rw [List.getD_eq_getElem _ _ (by simp [hdL]), List.getElem_map, List.getElem_range]
              rw [hget, Finset.sum_mul]
              exact Finset.sum_congr rfl fun q _ => by ring
            rw [h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hq' := Finset.mem_range.mp hq
            rw [← Finset.mul_sum, evalPoly_eq_sum_mr]
            have hlenQ : (mpDiffR q).length = L := by
              have := (hmp q hq').2.1
              have := (hmp q hq').1
              omega
            rw [hlenQ]
          rcases huPows n (by omega) with ⟨uR, huR, huEv⟩
          have hprod := mr30PolyMulTrunc_mem (L := L) huR hqSumMR (by simp [qSum])
          rcases hprod with ⟨hpLen, hpErr_nn, prodR, hprodMR, hprodApp⟩
          rcases mr30PolyAdd_mem hpR1 hprodMR (by omega) with ⟨sumR, hsumMR, hsumEv⟩
          refine ⟨by simp only [mr30PolyAdd, List.length_zipWith]; rw [show st.1.length = L from hL1, hpLen, min_self], by omega, sumR, hsumMR, fun r hv => ?_⟩
          rw [Finset.sum_range_succ, hsumEv]
          have h2 := hprodApp (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) hv
          rw [huEv r, hqSumEv] at h2
          have h1 := happ1 r hv
          have hrew : (∑ a ∈ Finset.range n, (radialU r - (trialMesh : ℝ) / 2) ^ a *
                ∑ q ∈ Finset.range 13, ((shellKernelCoeff s a q : ℝ) / 10000000000) *
                  evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) +
              (radialU r - (trialMesh : ℝ) / 2) ^ n *
                ∑ q ∈ Finset.range 13, ((shellKernelCoeff s n q : ℝ) / 10000000000) *
                  evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) -
              (evalPoly pR1 (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) +
               evalPoly prodR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) =
              ((∑ a ∈ Finset.range n, (radialU r - (trialMesh : ℝ) / 2) ^ a *
                ∑ q ∈ Finset.range 13, ((shellKernelCoeff s a q : ℝ) / 10000000000) *
                  evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
               evalPoly pR1 (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) +
              ((radialU r - (trialMesh : ℝ) / 2) ^ n *
                ∑ q ∈ Finset.range 13, ((shellKernelCoeff s n q : ℝ) / 10000000000) *
                  evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) -
               evalPoly prodR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) := by ring
          rw [hrew]
          have htri := abs_add_le
            ((∑ a ∈ Finset.range n, (radialU r - (trialMesh : ℝ) / 2) ^ a *
                ∑ q ∈ Finset.range 13, ((shellKernelCoeff s a q : ℝ) / 10000000000) *
                  evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
               evalPoly pR1 (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
            ((radialU r - (trialMesh : ℝ) / 2) ^ n *
                ∑ q ∈ Finset.range 13, ((shellKernelCoeff s n q : ℝ) / 10000000000) *
                  evalPoly (mpDiffR q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) -
               evalPoly prodR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
          push_cast; rw [add_div]; linarith
  exact haux 7 le_rfl

private lemma ibox30_mulFast_nonneg_mr {x y : IBox30}
    (hx1 : 0 ≤ x.lo) (hx2 : 0 ≤ x.hi) (hy1 : 0 ≤ y.lo) (hy2 : 0 ≤ y.hi) :
    0 ≤ (x.mulFast y).lo ∧ 0 ≤ (x.mulFast y).hi := by
  unfold IBox30.mulFast
  dsimp only
  have hp1 : 0 ≤ x.lo * y.lo := mul_nonneg hx1 hy1
  have hp2 : 0 ≤ x.lo * y.hi := mul_nonneg hx1 hy2
  have hp3 : 0 ≤ x.hi * y.lo := mul_nonneg hx2 hy1
  have hp4 : 0 ≤ x.hi * y.hi := mul_nonneg hx2 hy2
  have hmn : 0 ≤ intMinFast (intMinFast (x.lo * y.lo) (x.lo * y.hi)) (intMinFast (x.hi * y.lo) (x.hi * y.hi)) := by
    simp only [intMinFast_eq]; exact le_min (le_min hp1 hp2) (le_min hp3 hp4)
  have hmx : 0 ≤ intMaxFast (intMaxFast (x.lo * y.lo) (x.lo * y.hi)) (intMaxFast (x.hi * y.lo) (x.hi * y.hi)) := by
    simp only [intMaxFast_eq]; exact le_max_of_le_left (le_max_of_le_left hp1)
  exact ⟨by rw [fdivNat_eq_ediv _ iScale30Nat_pos]; exact Int.ediv_nonneg hmn (by omega),
         cdivNat_nonneg_mr hmx iScale30Nat_pos⟩

private lemma shellKernelErrAcc_hi_nonneg (s : Fin 11) (bm : IBox30) (errs : ℕ → ℤ)
    (hbm0 : 0 ≤ bm.lo ∧ 0 ≤ bm.hi) (herrQ_nn : ∀ q < 13, 0 ≤ errs q) :
    0 ≤ (shellKernelErrAcc s bm errs).hi := by
  unfold shellKernelErrAcc
  have hpow_nn : ∀ k : ℕ, 0 ≤ (bm.pow k).lo ∧ 0 ≤ (bm.pow k).hi := by
    intro k
    induction k with
    | zero =>
        change 0 ≤ (IBox30.ofInt 1).lo ∧ 0 ≤ (IBox30.ofInt 1).hi
        unfold IBox30.ofInt; dsimp only
        have hs := iScale30_pos.le
        exact ⟨by simpa using hs, by simpa using hs⟩
    | succ k ih =>
        exact ibox30_mulFast_nonneg_mr ih.1 ih.2 hbm0.1 hbm0.2
  have hq_nn : ∀ k : ℕ, 0 ≤ ((List.range 13).foldl (fun acc2 q =>
      let c := shellKernelCoeff s k q
      let cAbs : ℤ := if c < 0 then -c else c
      acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errs q))))
      (IBox30.ofInt 0)).lo ∧
      0 ≤ ((List.range 13).foldl (fun acc2 q =>
      let c := shellKernelCoeff s k q
      let cAbs : ℤ := if c < 0 then -c else c
      acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errs q))))
      (IBox30.ofInt 0)).hi := by
    intro k
    have haux : ∀ n ≤ 13, 0 ≤ ((List.range n).foldl (fun acc2 q =>
        let c := shellKernelCoeff s k q
        let cAbs : ℤ := if c < 0 then -c else c
        acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errs q))))
        (IBox30.ofInt 0)).lo ∧
        0 ≤ ((List.range n).foldl (fun acc2 q =>
        let c := shellKernelCoeff s k q
        let cAbs : ℤ := if c < 0 then -c else c
        acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errs q))))
        (IBox30.ofInt 0)).hi := by
      intro n hn
      induction n with
      | zero =>
          change 0 ≤ (IBox30.ofInt 0).lo ∧ 0 ≤ (IBox30.ofInt 0).hi
          unfold IBox30.ofInt; dsimp only; exact ⟨by simp, by simp⟩
      | succ n ih =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases ih (by omega) with ⟨h1, h2⟩
          set ca : ℤ := if shellKernelCoeff s k n < 0 then -(shellKernelCoeff s k n) else shellKernelCoeff s k n
          have hca : 0 ≤ ca := by dsimp [ca]; split_ifs <;> omega
          have hrat : 0 ≤ (IBox30.ofRat ca 10000000000).lo ∧ 0 ≤ (IBox30.ofRat ca 10000000000).hi := by
            unfold IBox30.ofRat; dsimp only
            have hprod : 0 ≤ ca * iScale30 := mul_nonneg hca iScale30_pos.le
            exact ⟨Int.ediv_nonneg hprod (by decide), Int.ediv_nonneg (by omega) (by decide)⟩
          have hb2 : 0 ≤ (IBox30.mk 0 (errs n)).lo ∧ 0 ≤ (IBox30.mk 0 (errs n)).hi := ⟨le_rfl, herrQ_nn n (by omega)⟩
          have hm := ibox30_mulFast_nonneg_mr hrat.1 hrat.2 hb2.1 hb2.2
          unfold IBox30.add; dsimp only; exact ⟨add_nonneg h1 hm.1, add_nonneg h2 hm.2⟩
    exact haux 13 le_rfl
  have houter : ∀ n, 0 ≤ ((List.range n).foldl (fun acc k =>
      let inner := (List.range 13).foldl (fun acc2 q =>
        let c := shellKernelCoeff s k q
        let cAbs : ℤ := if c < 0 then -c else c
        acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errs q)))) (IBox30.ofInt 0)
      acc.add ((bm.pow k).mulFast inner)) (IBox30.ofInt 0)).lo ∧
      0 ≤ ((List.range n).foldl (fun acc k =>
      let inner := (List.range 13).foldl (fun acc2 q =>
        let c := shellKernelCoeff s k q
        let cAbs : ℤ := if c < 0 then -c else c
        acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errs q)))) (IBox30.ofInt 0)
      acc.add ((bm.pow k).mulFast inner)) (IBox30.ofInt 0)).hi := by
    intro n
    induction n with
    | zero =>
        change 0 ≤ (IBox30.ofInt 0).lo ∧ 0 ≤ (IBox30.ofInt 0).hi
        unfold IBox30.ofInt; dsimp only; exact ⟨by simp, by simp⟩
    | succ n ih =>
        rw [@List.range_succ n, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only
        have hm := ibox30_mulFast_nonneg_mr (hpow_nn n).1 (hpow_nn n).2 (hq_nn n).1 (hq_nn n).2
        unfold IBox30.add; dsimp only; exact ⟨add_nonneg ih.1 hm.1, add_nonneg ih.2 hm.2⟩
  exact (houter 7).2

private lemma polyMem_absHi_sum_nonneg : ∀ {bs : List IBox} {rs : List ℝ},
    PolyMem bs rs → 0 ≤ (bs.map IBox.absHi).sum
  | [], [], _ => le_rfl
  | b :: bs, r :: rs, ⟨hb, htail⟩ => by
      simp only [List.map_cons, List.sum_cons]
      have h1 := IBox.abs_le_absHi hb
      have h2 : (0 : ℝ) ≤ (b.absHi : ℝ) / (iScale : ℝ) := (abs_nonneg r).trans h1
      have h3 : (0 : ℝ) ≤ (b.absHi : ℝ) := by
        rcases div_nonneg_iff.mp h2 with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · linarith [iScale_pos]
      have hb0 : 0 ≤ b.absHi := by exact_mod_cast h3
      have ht := polyMem_absHi_sum_nonneg htail
      omega
  | _ :: _, [], h => False.elim h
  | [], _ :: _, h => False.elim h

private lemma polyMem_evalPoly_abs_le : ∀ {bs : List IBox} {rs : List ℝ} {v : ℝ},
    |v| ≤ 1 → PolyMem bs rs →
    |evalPoly rs v| ≤ ((bs.map IBox.absHi).sum : ℝ) / (iScale : ℝ)
  | [], [], _, _, _ => by simp [evalPoly]
  | b :: bs, r :: rs, v, hv, ⟨hb, htail⟩ => by
      simp only [evalPoly, List.map_cons, List.sum_cons, Int.cast_add, add_div]
      have h1 := IBox.abs_le_absHi hb
      have h2 := polyMem_evalPoly_abs_le hv htail
      have h3 : |v * evalPoly rs v| ≤ |evalPoly rs v| := by
        rw [abs_mul]
        calc |v| * |evalPoly rs v| ≤ 1 * |evalPoly rs v| :=
              mul_le_mul_of_nonneg_right hv (abs_nonneg _)
          _ = |evalPoly rs v| := one_mul _
      exact (abs_add_le r (v * evalPoly rs v)).trans (add_le_add h1 (h3.trans h2))
  | _ :: _, [], _, _, h => False.elim h
  | [], _ :: _, _, _, h => False.elim h

private lemma shellKernelErrAcc_mem_mr (s : Fin 11) (bm : IBox30) (errs : ℕ → ℤ) (uAbs : ℝ)
    (hbm : bm.mem uAbs) (herrQ_nn : ∀ q < 13, 0 ≤ errs q) :
    (shellKernelErrAcc s bm errs).mem
      (∑ k ∈ Finset.range 7, uAbs ^ k *
        ∑ q ∈ Finset.range 13, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
          ((errs q : ℝ) / (iScale30 : ℝ))) := by
  unfold shellKernelErrAcc
  have hq_mem : ∀ k : ℕ, ((List.range 13).foldl (fun acc2 q =>
      let c := shellKernelCoeff s k q
      let cAbs : ℤ := if c < 0 then -c else c
      acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errs q))))
      (IBox30.ofInt 0)).mem
      (∑ q ∈ Finset.range 13, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
        ((errs q : ℝ) / (iScale30 : ℝ))) := by
    intro k
    have haux : ∀ n ≤ 13, ((List.range n).foldl (fun acc2 q =>
        let c := shellKernelCoeff s k q
        let cAbs : ℤ := if c < 0 then -c else c
        acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errs q))))
        (IBox30.ofInt 0)).mem
        (∑ q ∈ Finset.range n, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
          ((errs q : ℝ) / (iScale30 : ℝ))) := by
      intro n hn
      induction n with
      | zero => simpa using IBox30.mem_ofInt 0
      | succ n ih =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
          apply IBox30.mem_add (ih (by omega))
          apply IBox30.mem_mulFast
          · have h1 := IBox30.mem_ofRat
              (if shellKernelCoeff s k n < 0 then -(shellKernelCoeff s k n) else shellKernelCoeff s k n)
              (by decide : (0 : ℤ) < 10000000000)
            have habs : ((if shellKernelCoeff s k n < 0 then -(shellKernelCoeff s k n) else shellKernelCoeff s k n : ℤ) : ℝ) =
                |(shellKernelCoeff s k n : ℝ)| := by
              split_ifs with hlt
              · rw [Int.cast_neg, abs_of_neg (by exact_mod_cast hlt)]
              · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ shellKernelCoeff s k n by omega))]
            simpa [habs] using h1
          · refine ⟨by simp; exact div_nonneg (by exact_mod_cast herrQ_nn n (by omega)) iScale30_real_pos.le, le_rfl⟩
    exact haux 13 le_rfl
  have houter : ∀ n, ((List.range n).foldl (fun acc k =>
      let inner := (List.range 13).foldl (fun acc2 q =>
        let c := shellKernelCoeff s k q
        let cAbs : ℤ := if c < 0 then -c else c
        acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (errs q)))) (IBox30.ofInt 0)
      acc.add ((bm.pow k).mulFast inner)) (IBox30.ofInt 0)).mem
      (∑ k ∈ Finset.range n, uAbs ^ k *
        ∑ q ∈ Finset.range 13, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
          ((errs q : ℝ) / (iScale30 : ℝ))) := by
    intro n
    induction n with
    | zero => simpa using IBox30.mem_ofInt 0
    | succ n ih =>
        rw [@List.range_succ n, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
        dsimp only
        exact IBox30.mem_add ih (IBox30.mem_mulFast (IBox30.mem_pow hbm n) (hq_mem n))
  exact houter 7

theorem mem_shellPolyTruncBoxDataMR {shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L : ℕ}
    (hAB : A_sh ≤ B_sh) (hB : B_sh ≤ 98264) (hW_r : 0 < W_r) (hL : 0 < L) (hL27 : L ≤ 27)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W_r : ℝ))
    (hokA : checkMpRadialEval shId tagA idxA A_sh a b = true)
    (hokB : checkMpRadialEval shId tagB idxB B_sh a b = true) :
    let res := shellPolyTruncBoxDataMR shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L
    ∃ p : Fin 11 → List ℝ,
      (∀ s : Fin 11, ((res.getD s.1 ([], 0, 0)).1).length = L) ∧
      (∀ s : Fin 11, PolyMem (res.getD s.1 ([], 0, 0)).1 (p s)) ∧
      (∀ s : Fin 11, 0 ≤ (res.getD s.1 ([], 0, 0)).2.1) ∧
      (∀ s : Fin 11, 0 ≤ (res.getD s.1 ([], 0, 0)).2.2) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b,
        |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
          evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
          ((res.getD s.1 ([], 0, 0)).2.1 : ℝ) / (iScale : ℝ)) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b,
        |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ)| ≤
          ((res.getD s.1 ([], 0, 0)).2.2 : ℝ) / (iScale : ℝ)) := by
  have hWrr : (0 : ℝ) < (W_r : ℝ) := Nat.cast_pos.mpr hW_r
  have hv_le : ∀ r ∈ Finset.Ico a b, |((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)| ≤ 1 := fun r hr => by
    rw [abs_div, abs_of_pos hWrr, div_le_one hWrr]; exact hdist r hr
  set bList := mpRadialEvalMRList shId tagB idxB B_sh rc W_r L
  set aList := mpRadialEvalMRList shId tagA idxA A_sh rc W_r L
  set mpDiffs : List (List (ℤ × ℤ) × ℤ) :=
    (List.range 13).map (fun q =>
      let bRes := bList.getD q ([], 0)
      let aRes := aList.getD q ([], 0)
      (mr30PolySub bRes.1 aRes.1, bRes.2 + aRes.2))
  set mpDiffPolys := mpDiffs.map Prod.fst
  have hmpDiff_ex : ∀ q < 13, ∃ dR : List ℝ,
      (mpDiffPolys.getD q []).length = L ∧
      ListMR30 (mpDiffPolys.getD q []) dR ∧
      0 ≤ (mpDiffs.getD q ([], 0)).2 ∧
      ∀ r ∈ Finset.Ico a b,
        |(margPref (shellCapOfId shId) q (B_sh - r) - margPref (shellCapOfId shId) q (A_sh - r)) -
          evalPoly dR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
          ((mpDiffs.getD q ([], 0)).2 : ℝ) / (iScale30 : ℝ) := by
    intro q hq
    have hB' := mem_mpRadialEvalMRList hW_r hL hL27 hq hdist hokB
    have hA' := mem_mpRadialEvalMRList hW_r hL hL27 hq hdist hokA
    rcases hB' with ⟨hBL, hBe, pB, hpB, hapB⟩
    rcases hA' with ⟨hAL, hAe, pA, hpA, hapA⟩
    rcases mr30PolySub_mem hpB hpA (by omega) with ⟨dR, hdR, hdEv⟩
    have hgetD : mpDiffs.getD q ([], 0) =
        (mr30PolySub (bList.getD q ([], 0)).1 (aList.getD q ([], 0)).1,
         (bList.getD q ([], 0)).2 + (aList.getD q ([], 0)).2) := by
      dsimp [mpDiffs]
      rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
    have hgetP : mpDiffPolys.getD q [] = (mpDiffs.getD q ([], 0)).1 := by
      have hlenD : mpDiffs.length = 13 := by simp only [mpDiffs, List.length_map, List.length_range]
      dsimp only [mpDiffPolys]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, hlenD]; exact hq), List.getElem_map,
          List.getD_eq_getElem _ _ (by rw [hlenD]; exact hq)]
    rw [hgetP, hgetD]
    dsimp only
    refine ⟨dR, by simp only [mr30PolySub, List.length_zipWith]; rw [show (bList.getD q ([], 0)).1.length = L from hBL, show (aList.getD q ([], 0)).1.length = L from hAL, min_self], hdR, add_nonneg hBe hAe, fun r hr => ?_⟩
    rw [hdEv]
    have hrew : (margPref (shellCapOfId shId) q (B_sh - r) - margPref (shellCapOfId shId) q (A_sh - r)) -
        (evalPoly pB (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) - evalPoly pA (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) =
        (margPref (shellCapOfId shId) q (B_sh - r) - evalPoly pB (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
        (margPref (shellCapOfId shId) q (A_sh - r) - evalPoly pA (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) := by ring
    rw [hrew]
    have htri := abs_sub
      (margPref (shellCapOfId shId) q (B_sh - r) - evalPoly pB (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
      (margPref (shellCapOfId shId) q (A_sh - r) - evalPoly pA (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
    push_cast; rw [add_div]; linarith [hapB r hr, hapA r hr]
  choose mpDiffR hmpDiffR using fun q (hq : q < 13) => hmpDiff_ex q hq
  let mpDiffR' : ℕ → List ℝ := fun q => if hq : q < 13 then mpDiffR q hq else []
  set u0 := ibox30ToMR (IBox30.ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656))
  set u1 := ibox30ToMR (IBox30.ofRat ((W_r : ℤ) * 2742997) 258046918656)
  set uPows := uPowTableMRAux u0 u1 7 [mr30One]
  have hu0 : mr30Mem u0 (radialU rc - (trialMesh : ℝ) / 2) := by
    apply ibox30ToMR_mem
    have h1 := IBox30.mem_ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656)
      (by decide : (0 : ℤ) < 10 * 258046918656)
    convert h1 using 1; unfold radialU trialMesh; push_cast; ring
  have hu1 : mr30Mem u1 ((W_r : ℝ) * (trialMesh : ℝ)) := by
    apply ibox30ToMR_mem
    have h2 := IBox30.mem_ofRat ((W_r : ℤ) * 2742997) (by decide : (0 : ℤ) < 258046918656)
    convert h2 using 1; unfold trialMesh; push_cast; ring
  have huPows : ∀ k < 7, ∃ uR : List ℝ, ListMR30 (uPows.getD k []) uR ∧
      ∀ r : ℕ, evalPoly uR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) = (radialU r - (trialMesh : ℝ) / 2) ^ k := by
    intro k hk
    have h1 : ListMR30 [mr30One] [1] := ⟨rfl, fun i hi => by
      have : i = 0 := by simp at hi; exact hi
      subst this; exact mr30Mem_one⟩
    rcases uPowTableMRAux_getD hu0 hu1 7 k [mr30One] [1] h1 hk with ⟨uR, huR, huEv⟩
    refine ⟨uR, huR, fun r => ?_⟩
    rw [huEv]
    have harg : (radialU rc - (trialMesh : ℝ) / 2) + (W_r : ℝ) * (trialMesh : ℝ) * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
        radialU r - (trialMesh : ℝ) / 2 := by
      unfold radialU; field_simp [hWrr.ne']; ring
    simp [evalPoly, harg]
  set uA := IBox30.ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  set uB := IBox30.ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  set bm : IBox30 := ⟨0, intMaxFast uA.absHi uB.absHi⟩
  have hbm_mem : ∀ r ∈ Finset.Ico a b, bm.mem |radialU r - (trialMesh : ℝ) / 2| := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have huA_m : uA.mem (radialU a - (trialMesh : ℝ) / 2) := by
      have h1 := IBox30.mem_ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656)
        (by decide : (0 : ℤ) < 10 * 258046918656)
      convert h1 using 1; unfold radialU trialMesh; push_cast; ring
    have huB_m : uB.mem (radialU b - (trialMesh : ℝ) / 2) := by
      have h1 := IBox30.mem_ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656)
        (by decide : (0 : ℤ) < 10 * 258046918656)
      convert h1 using 1; unfold radialU trialMesh; push_cast; ring
    have htm : (0 : ℝ) ≤ (trialMesh : ℝ) := by unfold trialMesh; positivity
    have hle1 : radialU a - (trialMesh : ℝ) / 2 ≤ radialU r - (trialMesh : ℝ) / 2 := by
      unfold radialU
      have har : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
      nlinarith
    have hle2 : radialU r - (trialMesh : ℝ) / 2 ≤ radialU b - (trialMesh : ℝ) / 2 := by
      unfold radialU
      have hrb : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast hr.2.le
      nlinarith
    have habs : |radialU r - (trialMesh : ℝ) / 2| ≤
        max |radialU a - (trialMesh : ℝ) / 2| |radialU b - (trialMesh : ℝ) / 2| := by
      rw [abs_le]; constructor
      · linarith [neg_abs_le (radialU a - (trialMesh : ℝ) / 2), le_max_left |radialU a - (trialMesh : ℝ) / 2| |radialU b - (trialMesh : ℝ) / 2|]
      · linarith [le_abs_self (radialU b - (trialMesh : ℝ) / 2), le_max_right |radialU a - (trialMesh : ℝ) / 2| |radialU b - (trialMesh : ℝ) / 2|]
    have hmax : max |radialU a - (trialMesh : ℝ) / 2| |radialU b - (trialMesh : ℝ) / 2| ≤
        (intMaxFast uA.absHi uB.absHi : ℝ) / (iScale30 : ℝ) := by
      rw [intMaxFast_eq]
      have h1 := IBox30.abs_le_absHi huA_m
      have h2 := IBox30.abs_le_absHi huB_m
      refine max_le (h1.trans ?_) (h2.trans ?_)
      · exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left uA.absHi uB.absHi) iScale30_real_pos.le
      · exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right uA.absHi uB.absHi) iScale30_real_pos.le
    exact ⟨by dsimp only [bm]; simp [abs_nonneg], by dsimp only [bm]; exact habs.trans hmax⟩
  have hsk : ∀ s : Fin 11,
      let res := shellKernelPolyMR s uPows mpDiffPolys L
      res.1.length = L ∧ 0 ≤ res.2 ∧
      ∃ pR : List ℝ, ListMR30 res.1 pR ∧
        ∀ r : ℕ, |((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)| ≤ 1 →
          |(∑ k ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ k *
              ∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
                evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
            evalPoly pR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤ (res.2 : ℝ) / (iScale30 : ℝ) := by
    intro s
    exact shellKernelPolyMR_mem s hW_r huPows (by simp only [mpDiffPolys, mpDiffs, List.length_map, List.length_range]) (fun q hq => by
      dsimp [mpDiffR']; simp only [hq, ↓reduceDIte]
      exact ⟨(hmpDiffR q hq).1, (hmpDiffR q hq).2.1⟩)
  choose pR hpR using fun s : Fin 11 => (hsk s).2.2
  have hget_eq : ∀ s : Fin 11,
      (shellPolyTruncBoxDataMR shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).getD s.1 ([], 0, 0) =
      let res := shellKernelPolyMR s uPows mpDiffPolys L
      let pBox := res.1.map mr30ToIBox
      let err := IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi + res.2)
      (pBox, err, (pBox.map IBox.absHi).sum + err) := fun s =>
    shellPolyTruncBoxDataMRCore_getD uPows mpDiffs bm L s
  have hbm_hi_nn : 0 ≤ bm.hi := by
    have huA_m : uA.mem (radialU a - (trialMesh : ℝ) / 2) := by
      have h1 := IBox30.mem_ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656)
        (by decide : (0 : ℤ) < 10 * 258046918656)
      convert h1 using 1; unfold radialU trialMesh; push_cast; ring
    have h1 : (0 : ℝ) ≤ (uA.absHi : ℝ) / (iScale30 : ℝ) := (abs_nonneg _).trans (IBox30.abs_le_absHi huA_m)
    have h1z : 0 ≤ uA.absHi := by
      have : (0 : ℝ) ≤ (uA.absHi : ℝ) := by
        rcases div_nonneg_iff.mp h1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · linarith [iScale30_real_pos]
      exact_mod_cast this
    dsimp only [bm]
    rw [intMaxFast_eq]
    exact le_max_of_le_left h1z
  have herr_nn_all : ∀ s : Fin 11,
      0 ≤ IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi +
        (shellKernelPolyMR s uPows mpDiffPolys L).2) := by
    intro s
    apply IBox30.errToIBox_nonneg
    have hacc_nn : 0 ≤ (shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi :=
      shellKernelErrAcc_hi_nonneg s bm (fun q => (mpDiffs.getD q ([], 0)).2)
        ⟨le_rfl, hbm_hi_nn⟩ (fun q hq => (hmpDiffR q hq).2.2.1)
    have h2 := (hsk s).2.1
    omega
  have happ_all : ∀ s : Fin 11, ∀ r ∈ Finset.Ico a b,
      |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
        evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
        ((IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi +
          (shellKernelPolyMR s uPows mpDiffPolys L).2) : ℤ) : ℝ) / (iScale : ℝ) := by
    intro s r hr
    have hsk_raw : |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
        ∑ k ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ k *
          ∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
            evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
        ∑ k ∈ Finset.range 7, |radialU r - (trialMesh : ℝ) / 2| ^ k *
          ∑ q ∈ Finset.range 13, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
            (((mpDiffs.getD q ([], 0)).2 : ℝ) / (iScale30 : ℝ)) := by
      rw [trialShellKernel_eq_prefix hAB hB s r, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have hrew : (radialU r - (trialMesh : ℝ) / 2) ^ k *
          (∑ q ∈ Finset.range 13, (shellKernelCoeff s k q : ℝ) *
            (margPref (shellCapOfId shId) q (B_sh - r) - margPref (shellCapOfId shId) q (A_sh - r))) / 10000000000 -
          (radialU r - (trialMesh : ℝ) / 2) ^ k *
          ∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
            evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
          (radialU r - (trialMesh : ℝ) / 2) ^ k *
          ∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
            ((margPref (shellCapOfId shId) q (B_sh - r) - margPref (shellCapOfId shId) q (A_sh - r)) -
              evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) := by
        rw [mul_div_assoc, Finset.sum_div, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hrew, abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg _) k)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      have hq' := Finset.mem_range.mp hq
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000000000)]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) (by norm_num))
      simpa [mpDiffR', hq'] using (hmpDiffR q hq').2.2.2 r hr
    have hacc_mem := shellKernelErrAcc_mem_mr s bm (fun q => (mpDiffs.getD q ([], 0)).2)
      |radialU r - (trialMesh : ℝ) / 2| (hbm_mem r hr) (fun q hq => (hmpDiffR q hq).2.2.1)
    have h2 := (hpR s).2 r (hv_le r hr)
    have htri := abs_add_le
      (trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
        ∑ k ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ k *
          ∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
            evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
      ((∑ k ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ k *
          ∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
            evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
        evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
    have hle30 : |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
        evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
        (((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi +
          (shellKernelPolyMR s uPows mpDiffPolys L).2 : ℤ) : ℝ) / (iScale30 : ℝ) := by
      have hsub : trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
          evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
          (trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
            ∑ k ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ k *
              ∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
                evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) +
          ((∑ k ∈ Finset.range 7, (radialU r - (trialMesh : ℝ) / 2) ^ k *
              ∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
                evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
            evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) := by ring
      rw [hsub]
      push_cast; rw [add_div]
      linarith [htri, hsk_raw, hacc_mem.2, h2]
    exact hle30.trans (IBox30.errToIBox_ge _)
  refine ⟨pR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [hget_eq s]; dsimp only
    rw [List.length_map]; exact (hsk s).1
  · intro s
    rw [hget_eq s]; dsimp only
    exact (hpR s).1.to_polyMem
  · intro s
    rw [hget_eq s]; dsimp only
    exact herr_nn_all s
  · intro s
    rw [hget_eq s]; dsimp only
    have hsum_nn := polyMem_absHi_sum_nonneg (hpR s).1.to_polyMem
    have herr_nn := herr_nn_all s
    omega
  · intro s r hr
    rw [hget_eq s]; dsimp only
    exact happ_all s r hr
  · intro s r hr
    rw [hget_eq s]; dsimp only
    have hpBound := polyMem_evalPoly_abs_le (hv_le r hr) (hpR s).1.to_polyMem
    have happ := happ_all s r hr
    have htri2 := abs_add_le
      (trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
        evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
      (evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
    have hcancel : (trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
        evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) +
        evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
        trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) := by ring
    rw [hcancel] at htri2
    rw [Int.cast_add, add_div, add_comm]
    exact htri2.trans (add_le_add happ hpBound)

def addKernelPolyDataMR (A B : List (List IBox × ℤ × ℤ)) : List (List IBox × ℤ × ℤ) :=
  List.zipWith (fun x y => (List.zipWith IBox.add x.1 y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)) A B

lemma addKernelPolyDataMR_len {A B : List (List IBox × ℤ × ℤ)} (hA : A.length = 11) (hB : B.length = 11) :
    (addKernelPolyDataMR A B).length = 11 := by
  simp [addKernelPolyDataMR, hA, hB]

lemma addKernelPolyDataMR_getD {A B : List (List IBox × ℤ × ℤ)}
    (hA : A.length = 11) (hB : B.length = 11) (s : Fin 11) :
    (addKernelPolyDataMR A B).getD s.1 ([], 0, 0) =
      (List.zipWith IBox.add (A.getD s.1 ([], 0, 0)).1 (B.getD s.1 ([], 0, 0)).1,
       (A.getD s.1 ([], 0, 0)).2.1 + (B.getD s.1 ([], 0, 0)).2.1,
       (A.getD s.1 ([], 0, 0)).2.2 + (B.getD s.1 ([], 0, 0)).2.2) := by
  have hsA : s.1 < A.length := by omega
  have hsB : s.1 < B.length := by omega
  have hsZ : s.1 < (addKernelPolyDataMR A B).length := by simp [addKernelPolyDataMR, hA, hB, s.2]
  rw [List.getD_eq_getElem _ _ hsZ, List.getD_eq_getElem _ _ hsA, List.getD_eq_getElem _ _ hsB]
  simp [addKernelPolyDataMR]

def k01PolyBoxDataMR (t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L : ℕ) :
    List (List IBox × ℤ × ℤ) :=
  addKernelPolyDataMR
    (shellPolyTruncBoxDataMR 0 0 89197 t0A i0A t0B i0B a b rc W L)
    (shellPolyTruncBoxDataMR 1 89197 95599 t1A i1A t1B i1B a b rc W L)

lemma k01PolyBoxDataMR_len (t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L : ℕ) :
    (k01PolyBoxDataMR t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L).length = 11 :=
  addKernelPolyDataMR_len (shellPolyTruncBoxDataMR_len ..) (shellPolyTruncBoxDataMR_len ..)

private def shellPolyFromListsMR (aList bList : List (List (ℤ × ℤ) × ℤ))
    (uPows : List (List (ℤ × ℤ))) (bm : IBox30) (L : ℕ) : List (List IBox × ℤ × ℤ) :=
  let mpDiffs : List (List (ℤ × ℤ) × ℤ) :=
    (List.range 13).map (fun q =>
      let bRes := bList.getD q ([], 0)
      let aRes := aList.getD q ([], 0)
      (mr30PolySub bRes.1 aRes.1, bRes.2 + aRes.2))
  shellPolyTruncBoxDataMRCore uPows mpDiffs bm L

private lemma mpRadialEvalMRList_tag1_indep (shId1 shId2 idx X rc W_r L : ℕ) :
    mpRadialEvalMRList shId1 1 idx X rc W_r L = mpRadialEvalMRList shId2 1 idx X rc W_r L := by
  unfold mpRadialEvalMRList
  simp only [show (1 == 0) = false from rfl, show (1 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte]

def k012PolyBoxDataMR (t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ) :
    List (List IBox × ℤ × ℤ) :=
  let u0 := ibox30ToMR (IBox30.ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656))
  let u1 := ibox30ToMR (IBox30.ofRat ((W : ℤ) * 2742997) 258046918656)
  let uPows := uPowTableMRAux u0 u1 7 [mr30One]
  let uA := IBox30.ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let uB := IBox30.ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let bm : IBox30 := ⟨0, intMaxFast uA.absHi uB.absHi⟩
  let a0 := mpRadialEvalMRList 0 t0A i0A 0 rc W L
  let b0 := mpRadialEvalMRList 0 t0B i0B 89197 rc W L
  let a1 := if t1A == 1 && t0B == 1 && i1A == i0B then b0 else mpRadialEvalMRList 1 t1A i1A 89197 rc W L
  let b1 := mpRadialEvalMRList 1 t1B i1B 95599 rc W L
  let a2 := if t2A == 1 && t1B == 1 && i2A == i1B then b1 else mpRadialEvalMRList 2 t2A i2A 95599 rc W L
  let b2 := mpRadialEvalMRList 2 t2B i2B 98264 rc W L
  addKernelPolyDataMR
    (addKernelPolyDataMR (shellPolyFromListsMR a0 b0 uPows bm L) (shellPolyFromListsMR a1 b1 uPows bm L))
    (shellPolyFromListsMR a2 b2 uPows bm L)

lemma k012PolyBoxDataMR_eq_shells (t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ) :
    k012PolyBoxDataMR t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L =
      addKernelPolyDataMR
        (k01PolyBoxDataMR t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L)
        (shellPolyTruncBoxDataMR 2 95599 98264 t2A i2A t2B i2B a b rc W L) := by
  have ha1 : (if (t1A == 1 && t0B == 1 && i1A == i0B) = true
      then mpRadialEvalMRList 0 t0B i0B 89197 rc W L
      else mpRadialEvalMRList 1 t1A i1A 89197 rc W L) =
      mpRadialEvalMRList 1 t1A i1A 89197 rc W L := by
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨ht1, ht0⟩, hi⟩; subst ht1; subst ht0; subst hi
      exact mpRadialEvalMRList_tag1_indep 0 1 _ 89197 rc W L
    · rfl
  have ha2 : (if (t2A == 1 && t1B == 1 && i2A == i1B) = true
      then mpRadialEvalMRList 1 t1B i1B 95599 rc W L
      else mpRadialEvalMRList 2 t2A i2A 95599 rc W L) =
      mpRadialEvalMRList 2 t2A i2A 95599 rc W L := by
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨ht2, ht1⟩, hi⟩; subst ht2; subst ht1; subst hi
      exact mpRadialEvalMRList_tag1_indep 1 2 _ 95599 rc W L
    · rfl
  unfold k012PolyBoxDataMR k01PolyBoxDataMR shellPolyTruncBoxDataMR shellPolyFromListsMR
  simp only [ha1, ha2]

lemma k012PolyBoxDataMR_len (t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ) :
    (k012PolyBoxDataMR t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L).length = 11 := by
  rw [k012PolyBoxDataMR_eq_shells]
  exact addKernelPolyDataMR_len (k01PolyBoxDataMR_len ..) (shellPolyTruncBoxDataMR_len ..)

private lemma polyMem_zipWith_add : ∀ {psB qsB : List IBox} {ps qs : List ℝ},
    PolyMem psB ps → PolyMem qsB qs →
    PolyMem (List.zipWith IBox.add psB qsB) (List.zipWith (· + ·) ps qs)
  | [], _, [], _, _, _ => by simp [PolyMem]
  | _, [], _, [], _, _ => by simp [PolyMem]
  | aB :: psB, bB :: qsB, a :: ps, b :: qs, ha, hb =>
      ⟨IBox.mem_add ha.1 hb.1, polyMem_zipWith_add ha.2 hb.2⟩
  | [], _, _ :: _, _, h, _ => False.elim h
  | _ :: _, _, [], _, h, _ => False.elim h
  | _, [], _, _ :: _, _, h => False.elim h
  | _, _ :: _, _, [], _, h => False.elim h

lemma mem_addKernelPolyDataMR {A B : List (List IBox × ℤ × ℤ)} {fA fB : Fin 11 → ℕ → ℝ} {a b rc W L : ℕ}
    (hALen : A.length = 11) (hBLen : B.length = 11)
    (hA : ∃ p : Fin 11 → List ℝ,
      (∀ s : Fin 11, ((A.getD s.1 ([], 0, 0)).1).length = L) ∧
      (∀ s : Fin 11, PolyMem (A.getD s.1 ([], 0, 0)).1 (p s)) ∧
      (∀ s : Fin 11, 0 ≤ (A.getD s.1 ([], 0, 0)).2.1) ∧
      (∀ s : Fin 11, 0 ≤ (A.getD s.1 ([], 0, 0)).2.2) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b, |fA s r - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ ((A.getD s.1 ([], 0, 0)).2.1 : ℝ) / (iScale : ℝ)) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b, |fA s r| ≤ ((A.getD s.1 ([], 0, 0)).2.2 : ℝ) / (iScale : ℝ)))
    (hB : ∃ p : Fin 11 → List ℝ,
      (∀ s : Fin 11, ((B.getD s.1 ([], 0, 0)).1).length = L) ∧
      (∀ s : Fin 11, PolyMem (B.getD s.1 ([], 0, 0)).1 (p s)) ∧
      (∀ s : Fin 11, 0 ≤ (B.getD s.1 ([], 0, 0)).2.1) ∧
      (∀ s : Fin 11, 0 ≤ (B.getD s.1 ([], 0, 0)).2.2) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b, |fB s r - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ ((B.getD s.1 ([], 0, 0)).2.1 : ℝ) / (iScale : ℝ)) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b, |fB s r| ≤ ((B.getD s.1 ([], 0, 0)).2.2 : ℝ) / (iScale : ℝ))) :
    let res := addKernelPolyDataMR A B
    ∃ p : Fin 11 → List ℝ,
      (∀ s : Fin 11, ((res.getD s.1 ([], 0, 0)).1).length = L) ∧
      (∀ s : Fin 11, PolyMem (res.getD s.1 ([], 0, 0)).1 (p s)) ∧
      (∀ s : Fin 11, 0 ≤ (res.getD s.1 ([], 0, 0)).2.1) ∧
      (∀ s : Fin 11, 0 ≤ (res.getD s.1 ([], 0, 0)).2.2) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b, |(fA s r + fB s r) - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ ((res.getD s.1 ([], 0, 0)).2.1 : ℝ) / (iScale : ℝ)) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b, |fA s r + fB s r| ≤ ((res.getD s.1 ([], 0, 0)).2.2 : ℝ) / (iScale : ℝ)) := by
  rcases hA with ⟨pA, hAL, hAM, hAe, hAk, hAap, hAbd⟩
  rcases hB with ⟨pB, hBL, hBM, hBe, hBk, hBap, hBbd⟩
  refine ⟨fun s => List.zipWith (· + ·) (pA s) (pB s), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; rw [addKernelPolyDataMR_getD hALen hBLen s]; dsimp only; simp only [List.length_zipWith, hAL s, hBL s, min_self]
  · intro s
    rw [addKernelPolyDataMR_getD hALen hBLen s]; dsimp only
    exact polyMem_zipWith_add (hAM s) (hBM s)
  · intro s; rw [addKernelPolyDataMR_getD hALen hBLen s]; dsimp only; have := hAe s; have := hBe s; omega
  · intro s; rw [addKernelPolyDataMR_getD hALen hBLen s]; dsimp only; have := hAk s; have := hBk s; omega
  · intro s r hr
    rw [addKernelPolyDataMR_getD hALen hBLen s]; dsimp only
    have hEv : evalPoly (List.zipWith (· + ·) (pA s) (pB s)) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) =
        evalPoly (pA s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) + evalPoly (pB s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) := by
      rw [evalPoly_eq_sum_mr, evalPoly_eq_sum_mr, evalPoly_eq_sum_mr]
      have hlA : (pA s).length = L := by rw [← (hAM s).length_eq, hAL s]
      have hlB : (pB s).length = L := by rw [← (hBM s).length_eq, hBL s]
      have hlZ : (List.zipWith (· + ·) (pA s) (pB s)).length = L := by simp [hlA, hlB]
      rw [hlZ, hlA, hlB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [List.getD_eq_getElem _ _ (by omega : k < (List.zipWith (· + ·) (pA s) (pB s)).length),
          List.getElem_zipWith,
          List.getD_eq_getElem _ _ (by omega : k < (pA s).length),
          List.getD_eq_getElem _ _ (by omega : k < (pB s).length)]
      ring
    rw [hEv]
    have hrew : fA s r + fB s r - (evalPoly (pA s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) +
        evalPoly (pB s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))) =
        (fA s r - evalPoly (pA s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))) +
        (fB s r - evalPoly (pB s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))) := by ring
    rw [hrew]
    have htri := abs_add_le (fA s r - evalPoly (pA s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)))
      (fB s r - evalPoly (pB s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)))
    push_cast; rw [add_div]; linarith [hAap s r hr, hBap s r hr]
  · intro s r hr
    rw [addKernelPolyDataMR_getD hALen hBLen s]
    have htri := abs_add_le (fA s r) (fB s r)
    push_cast; rw [add_div]; linarith [hAbd s r hr, hBbd s r hr]

def k0PolyBoxDataMR (t0A i0A t0B i0B a b rc W L : ℕ) :
    List (List IBox × ℤ × ℤ) :=
  shellPolyTruncBoxDataMR 0 0 89197 t0A i0A t0B i0B a b rc W L

lemma k0PolyBoxDataMR_len (t0A i0A t0B i0B a b rc W L : ℕ) :
    (k0PolyBoxDataMR t0A i0A t0B i0B a b rc W L).length = 11 :=
  shellPolyTruncBoxDataMR_len ..

lemma mem_k0PolyBoxDataMR {t0A i0A t0B i0B a b rc W L : ℕ}
    (hW : 0 < W) (hL : 0 < L) (hL27 : L ≤ 27)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    (hok0A : checkMpRadialEval 0 t0A i0A 0 a b = true)
    (hok0B : checkMpRadialEval 0 t0B i0B 89197 a b = true) :
    let res := k0PolyBoxDataMR t0A i0A t0B i0B a b rc W L
    ∃ p : Fin 11 → List ℝ,
      (∀ s : Fin 11, ((res.getD s.1 ([], 0, 0)).1).length = L) ∧
      (∀ s : Fin 11, PolyMem (res.getD s.1 ([], 0, 0)).1 (p s)) ∧
      (∀ s : Fin 11, 0 ≤ (res.getD s.1 ([], 0, 0)).2.1) ∧
      (∀ s : Fin 11, 0 ≤ (res.getD s.1 ([], 0, 0)).2.2) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b,
        |trialKernel0 s r / (10000000000 : ℝ) - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤
          ((res.getD s.1 ([], 0, 0)).2.1 : ℝ) / (iScale : ℝ)) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b,
        |trialKernel0 s r / (10000000000 : ℝ)| ≤ ((res.getD s.1 ([], 0, 0)).2.2 : ℝ) / (iScale : ℝ)) := by
  simpa [k0PolyBoxDataMR, trialKernel0, shellCapOfId] using
    mem_shellPolyTruncBoxDataMR (shId := 0) (A_sh := 0) (B_sh := 89197) (L := L)
      (by decide) (by decide) hW hL hL27 hdist hok0A hok0B

lemma mem_k01PolyBoxDataMR {t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L : ℕ}
    (hW : 0 < W) (hL : 0 < L) (hL27 : L ≤ 27)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    (hok0A : checkMpRadialEval 0 t0A i0A 0 a b = true)
    (hok0B : checkMpRadialEval 0 t0B i0B 89197 a b = true)
    (hok1A : checkMpRadialEval 1 t1A i1A 89197 a b = true)
    (hok1B : checkMpRadialEval 1 t1B i1B 95599 a b = true) :
    let res := k01PolyBoxDataMR t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L
    ∃ p : Fin 11 → List ℝ,
      (∀ s : Fin 11, ((res.getD s.1 ([], 0, 0)).1).length = L) ∧
      (∀ s : Fin 11, PolyMem (res.getD s.1 ([], 0, 0)).1 (p s)) ∧
      (∀ s : Fin 11, 0 ≤ (res.getD s.1 ([], 0, 0)).2.1) ∧
      (∀ s : Fin 11, 0 ≤ (res.getD s.1 ([], 0, 0)).2.2) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b,
        |trialKernel01 s r / (10000000000 : ℝ) - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤
          ((res.getD s.1 ([], 0, 0)).2.1 : ℝ) / (iScale : ℝ)) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b,
        |trialKernel01 s r / (10000000000 : ℝ)| ≤ ((res.getD s.1 ([], 0, 0)).2.2 : ℝ) / (iScale : ℝ)) := by
  have h0 := mem_k0PolyBoxDataMR (L := L) hW hL hL27 hdist hok0A hok0B
  have h1 := mem_shellPolyTruncBoxDataMR (shId := 1) (A_sh := 89197) (B_sh := 95599) (L := L)
    (by decide) (by decide) hW hL hL27 hdist hok1A hok1B
  have hadd := mem_addKernelPolyDataMR (k0PolyBoxDataMR_len ..) (shellPolyTruncBoxDataMR_len ..) h0 h1
  simpa [k01PolyBoxDataMR, k0PolyBoxDataMR, trialKernel01, shellCapOfId, add_div] using hadd

lemma mem_k012PolyBoxDataMR {t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ}
    (hW : 0 < W) (hL : 0 < L) (hL27 : L ≤ 27)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    (hok0A : checkMpRadialEval 0 t0A i0A 0 a b = true)
    (hok0B : checkMpRadialEval 0 t0B i0B 89197 a b = true)
    (hok1A : checkMpRadialEval 1 t1A i1A 89197 a b = true)
    (hok1B : checkMpRadialEval 1 t1B i1B 95599 a b = true)
    (hok2A : checkMpRadialEval 2 t2A i2A 95599 a b = true)
    (hok2B : checkMpRadialEval 2 t2B i2B 98264 a b = true) :
    let res := k012PolyBoxDataMR t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L
    ∃ p : Fin 11 → List ℝ,
      (∀ s : Fin 11, ((res.getD s.1 ([], 0, 0)).1).length = L) ∧
      (∀ s : Fin 11, PolyMem (res.getD s.1 ([], 0, 0)).1 (p s)) ∧
      (∀ s : Fin 11, 0 ≤ (res.getD s.1 ([], 0, 0)).2.1) ∧
      (∀ s : Fin 11, 0 ≤ (res.getD s.1 ([], 0, 0)).2.2) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b,
        |trialKernel012 s r / (10000000000 : ℝ) - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤
          ((res.getD s.1 ([], 0, 0)).2.1 : ℝ) / (iScale : ℝ)) ∧
      (∀ s : Fin 11, ∀ r ∈ Finset.Ico a b,
        |trialKernel012 s r / (10000000000 : ℝ)| ≤ ((res.getD s.1 ([], 0, 0)).2.2 : ℝ) / (iScale : ℝ)) := by
  have h01 := mem_k01PolyBoxDataMR (L := L) hW hL hL27 hdist hok0A hok0B hok1A hok1B
  have h2 := mem_shellPolyTruncBoxDataMR (shId := 2) (A_sh := 95599) (B_sh := 98264) (L := L)
    (by decide) (by decide) hW hL hL27 hdist hok2A hok2B
  have hadd := mem_addKernelPolyDataMR (k01PolyBoxDataMR_len ..) (shellPolyTruncBoxDataMR_len ..) h01 h2
  rw [← k012PolyBoxDataMR_eq_shells] at hadd
  simpa [trialKernel012, shellCapOfId, add_div] using hadd

def k012PolyBoxMR (t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ) :
    (Fin 11 → List IBox) × (Fin 11 → ℤ) × (Fin 11 → ℤ) :=
  let d := k012PolyBoxDataMR t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L
  (fun s => (d.getD s.1 ([], 0, 0)).1,
   fun s => (d.getD s.1 ([], 0, 0)).2.1,
   fun s => (d.getD s.1 ([], 0, 0)).2.2)

lemma mem_k012PolyBoxMR {t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ}
    (hW : 0 < W) (hL : 0 < L) (hL27 : L ≤ 27)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    (hok0A : checkMpRadialEval 0 t0A i0A 0 a b = true)
    (hok0B : checkMpRadialEval 0 t0B i0B 89197 a b = true)
    (hok1A : checkMpRadialEval 1 t1A i1A 89197 a b = true)
    (hok1B : checkMpRadialEval 1 t1B i1B 95599 a b = true)
    (hok2A : checkMpRadialEval 2 t2A i2A 95599 a b = true)
    (hok2B : checkMpRadialEval 2 t2B i2B 98264 a b = true) :
    let res := k012PolyBoxMR t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L
    ∃ p : Fin 11 → List ℝ,
      (∀ s, (res.1 s).length = L) ∧ (∀ s, PolyMem (res.1 s) (p s)) ∧
      (∀ s, 0 ≤ res.2.1 s) ∧ (∀ s, 0 ≤ res.2.2 s) ∧
      (∀ s, ∀ r ∈ Finset.Ico a b,
        |trialKernel012 s r / (10000000000 : ℝ) - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤
          (res.2.1 s : ℝ) / (iScale : ℝ)) ∧
      (∀ s, ∀ r ∈ Finset.Ico a b,
        |trialKernel012 s r / (10000000000 : ℝ)| ≤ (res.2.2 s : ℝ) / (iScale : ℝ)) :=
  mem_k012PolyBoxDataMR hW hL hL27 hdist hok0A hok0B hok1A hok1B hok2A hok2B

end TrialJCertRadialMR3

end PrimeGap186
