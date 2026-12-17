import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertRadialMRBase

open scoped BigOperators
open Real

namespace PrimeGap186

section TrialJCertRadialMR2

/-! ### Hoisted `faulhaberTable30` & `mpRadialEvalMRList` -/

private def faulhaberScaled30MR (row : List ℕ) (k W : ℕ) : List IBox30 :=
  let zero := IBox30.ofInt 0
  (List.range (k + 2)).map (fun deg =>
    if deg == 0 then zero
    else
      let r := k + 1 - deg
      let br := bernoulliRatTable.getD r (0, 1)
      let num := ((row.getD r 0 : ℕ) : ℤ) * br.1
      let den := ((k + 1 : ℕ) : ℤ) * br.2 * ((W : ℤ) ^ r)
      if num == 0 then zero else IBox30.ofRat num den)

private lemma faulhaberScaled30MR_eq {k W : ℕ} (hk : k < 26) :
    faulhaberScaled30MR ((pascalTableMR 26).getD (k + 1) []) k W = faulhaberScaled30 k W := by
  unfold faulhaberScaled30MR faulhaberScaled30
  refine List.map_congr_left (fun deg _ => ?_)
  dsimp only
  rw [pascalTableMR_getD (by omega : k + 1 ≤ 26)]

private def faulhaberTable30MR (W : ℕ) : List (List IBox30) :=
  let pt := pascalTableMR 26
  (List.range 26).map (fun k => faulhaberScaled30MR (pt.getD (k + 1) []) k W)

private def prefixIntegratePoly30MR (mp0 : IBox30) (W : ℕ) (faul : List (List IBox30))
    (cs : List IBox30) : List IBox30 :=
  let wBox := IBox30.ofInt (W : ℤ)
  (List.range cs.length).foldl (fun acc k =>
    let ck := cs.getD k (IBox30.ofInt 0)
    p30Add acc (p30Scale (wBox.mulFast ck) (faul.getD k []))) [mp0]

private lemma foldl_congr_mem_mr {α β : Type*} (l : List β) (f g : α → β → α)
    (h : ∀ a b, b ∈ l → f a b = g a b) (init : α) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [h init x (List.mem_cons_self ..)]
      exact ih (fun a b hb => h a b (List.mem_cons_of_mem x hb)) _

private lemma prefixIntegratePoly30MR_eq (mp0 : IBox30) (W : ℕ) (cs : List IBox30)
    (hlen : cs.length ≤ 26) :
    prefixIntegratePoly30MR mp0 W (faulhaberTable30MR W) cs = prefixIntegratePoly30 mp0 W cs := by
  unfold prefixIntegratePoly30MR prefixIntegratePoly30 faulhaberTable30MR
  dsimp only
  refine foldl_congr_mem_mr (List.range cs.length) _ _ (fun acc k hk => ?_) _
  have hk' : k < 26 := by have := List.mem_range.mp hk; omega
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hk'),
      List.getElem_map, List.getElem_range, faulhaberScaled30MR_eq hk']

private lemma p30Add_len_le (p q : List IBox30) : (p30Add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [p30Add]
  | cons a p ih =>
      cases q with
      | nil => simp [p30Add]
      | cons b q => simp [p30Add, ih q]

private lemma prefixIntegratePoly30_len_le (mp0 : IBox30) (W : ℕ) (cs : List IBox30) :
    (prefixIntegratePoly30 mp0 W cs).length ≤ cs.length + 1 := by
  unfold prefixIntegratePoly30
  have haux : ∀ n (init : List IBox30),
      ((List.range n).foldl (fun acc k =>
        let ck := cs.getD k (IBox30.ofInt 0)
        p30Add acc (p30Scale ((IBox30.ofInt (W : ℤ)).mulFast ck) (faulhaberScaled30 k W))) init).length ≤
        max init.length (n + 1) := by
    intro n
    induction n with
    | zero => intro init; simp
    | succ n ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [p30Add_len_le]
        have h1 := ih init
        have h2 : (p30Scale ((IBox30.ofInt (W : ℤ)).mulFast (cs.getD n (IBox30.ofInt 0)))
            (faulhaberScaled30 n W)).length = n + 2 := by
          simp [p30Scale, faulhaberScaled30]
        omega
  have h := haux cs.length [mp0]
  simp only [List.length_singleton] at h
  omega

private def midPowTable30MRAux (lin : List IBox30) : ℕ → List IBox30 → List (List IBox30)
  | 0, _ => []
  | n + 1, cur => cur :: midPowTable30MRAux lin n (p30Mul cur lin)

private lemma midPowTable30MRAux_getD (lin : List IBox30) :
    ∀ (n q : ℕ) (cur : List IBox30), q < n →
      (midPowTable30MRAux lin n cur).getD q [] = midPowPoly30Aux lin q cur
  | 0, _, _, h => by omega
  | n + 1, 0, cur, _ => rfl
  | n + 1, q + 1, cur, h => by
      simp only [midPowTable30MRAux, List.getD_cons_succ, midPowPoly30Aux]
      exact midPowTable30MRAux_getD lin n q (p30Mul cur lin) (by omega)

private def midPowTable30MR (N₀ W : ℕ) : List (List IBox30) :=
  let t0 := IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox30.ofRat ((W : ℤ) * 2742997) 258046918656
  midPowTable30MRAux [t0, wh] 13 [IBox30.ofInt 1]

private lemma midPowTable30MR_getD (N₀ W q : ℕ) (hq : q < 13) :
    (midPowTable30MR N₀ W).getD q [] = midPowPoly30 N₀ W q :=
  midPowTable30MRAux_getD _ 13 q _ hq

private def ibox30PowTableMRAux (a : IBox30) : ℕ → IBox30 → List IBox30
  | 0, _ => []
  | n + 1, cur => cur :: ibox30PowTableMRAux a n (cur.mulFast a)

private lemma ibox30PowTableMRAux_getD (a : IBox30) :
    ∀ (n q k : ℕ), q < n →
      (ibox30PowTableMRAux a n (a.pow k)).getD q (IBox30.ofInt 0) = a.pow (k + q)
  | 0, _, _, h => by omega
  | n + 1, 0, k, _ => by simp [ibox30PowTableMRAux]
  | n + 1, q + 1, k, h => by
      simp only [ibox30PowTableMRAux, List.getD_cons_succ]
      have h1 : (a.pow k).mulFast a = a.pow (k + 1) := rfl
      rw [h1, ibox30PowTableMRAux_getD a n q (k + 1) (by omega)]
      congr 1; omega

private def ibox30PowTable13MR (a : IBox30) : List IBox30 :=
  ibox30PowTableMRAux a 13 (IBox30.ofInt 1)

private lemma ibox30PowTable13MR_getD (a : IBox30) (q : ℕ) (hq : q < 13) :
    (ibox30PowTable13MR a).getD q (IBox30.ofInt 0) = a.pow q := by
  simpa [ibox30PowTable13MR, IBox30.pow] using ibox30PowTableMRAux_getD a 13 q 0 hq

def margLtCRadialMRList (mpRow : List IBox30) (N₀ N₁ X rc W_r L : ℕ) :
    List (List (ℤ × ℤ) × ℤ) :=
  let W_b := N₁ - N₀
  let tm := IBox30.ofRat 2742997 258046918656
  let pProf := p30Scale tm (profPoly30 N₀ W_b 26)
  let eProf := (tm.mulFast (profPolyErr30 N₀ W_b 26)).hi
  let midPows := midPowTable30MR N₀ W_b
  let midEnd := IBox30.ofRat ((2 * ((N₀ + W_b : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)
  let midEndPows := ibox30PowTable13MR midEnd
  let faul := faulhaberTable30MR W_b
  let c0 := ibox30ToMR (IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (N₀ : ℤ)) (W_b : ℤ))
  let c1 := ibox30ToMR (IBox30.ofRat (-(W_r : ℤ)) (W_b : ℤ))
  let mat := mkAffineMatMR c0 c1 26 L
  let wBox := IBox30.ofInt (W_b : ℤ)
  (List.range 13).map (fun q =>
    let mp0 := mpRow.getD q (IBox30.ofInt 0)
    let pMid := midPows.getD q []
    let full := p30Mul pProf pMid
    let cs := full.take 26
    let truncHi := p30TruncErrHi full 26
    let eBox := ((IBox30.mk 0 eProf).mulFast (midEndPows.getD q (IBox30.ofInt 0))).add (IBox30.mk 0 truncHi)
    let errHi := (wBox.mulFast eBox).hi
    let pref := prefixIntegratePoly30MR mp0 W_b faul cs
    let comp := applyAffineMatMR mat L (pref.map ibox30ToMR)
    (comp.1, errHi + comp.2))

def margMidRadialMRList (mpRow : List IBox30) (C_sh N₀ N₁ X rc W_r L : ℕ) (logA : IBox30) :
    List (List (ℤ × ℤ) × ℤ) :=
  let W_b := N₁ - N₀
  let tm := IBox30.ofRat 2742997 258046918656
  let pProf := p30Scale tm (profPoly30 N₀ W_b 26)
  let eProf := (tm.mulFast (profPolyErr30 N₀ W_b 26)).hi
  let A := IBox30.ofRat (2 * (N₀ : ℤ) + 1) (2 * (C_sh : ℤ))
  let B := IBox30.ofRat (W_b : ℤ) (C_sh : ℤ)
  let pRho0 := oneSubLogCoeffs30 A B logA 26
  let pEm := p30Scale (IBox30.ofRat 1 6) (invLinSqCoeffs30 (IBox30.ofInt (2 * (N₀ : ℤ) + 1)) (IBox30.ofInt (2 * (W_b : ℤ))) 26)
  let pRho := p30Add pRho0 pEm
  let eRho := rhoMidErr30 N₀ W_b 26
  let rp := p30ProdTrunc pRho pProf eRho eProf 26
  let midPows := midPowTable30MR N₀ W_b
  let faul := faulhaberTable30MR W_b
  let c0 := ibox30ToMR (IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (N₀ : ℤ)) (W_b : ℤ))
  let c1 := ibox30ToMR (IBox30.ofRat (-(W_r : ℤ)) (W_b : ℤ))
  let mat := mkAffineMatMR c0 c1 26 L
  let wBox := IBox30.ofInt (W_b : ℤ)
  (List.range 13).map (fun q =>
    let mp0 := mpRow.getD q (IBox30.ofInt 0)
    let pMid := midPows.getD q []
    let tot := p30ProdTrunc rp.1 pMid rp.2 0 26
    let errHi := (wBox.mulFast (IBox30.mk 0 tot.2)).hi
    let pref := prefixIntegratePoly30MR mp0 W_b faul tot.1
    let comp := applyAffineMatMR mat L (pref.map ibox30ToMR)
    (comp.1, errHi + comp.2))

def mpRadialEvalMRList (shId tag idx X rc W_r L : ℕ) : List (List (ℤ × ℤ) × ℤ) :=
  if tag == 0 then
    List.replicate 13 (List.replicate L mr30Zero, 0)
  else if tag == 1 then
    let blk := margPrefCommonBlocks.getD idx (0, 0)
    let mpRow := mpCommonEnds30.getD idx []
    margLtCRadialMRList mpRow blk.1 blk.2 X rc W_r L
  else if tag == 2 then
    let C_sh := shellCapOfId shId
    let blk := (shellTailBlocks30 shId).getD idx (0, 0, 0, 0)
    let mpRow := (shellTailEnds30 shId).getD idx []
    if blk.2.1 ≤ C_sh then
      margLtCRadialMRList mpRow blk.1 blk.2.1 X rc W_r L
    else
      margMidRadialMRList mpRow C_sh blk.1 blk.2.1 X rc W_r L (IBox30.mk blk.2.2.1 blk.2.2.2)
  else
    let mpRow := mpTailEnds30_2.getD 14 []
    (List.range 13).map (fun q =>
      (ibox30ToMR (mpRow.getD q (IBox30.ofInt 0)) :: List.replicate (L - 1) mr30Zero,
       125000000000000000000000000000))

private lemma evalPoly_replicate_zero (k : ℕ) (x : ℝ) :
    evalPoly (List.replicate k (0 : ℝ)) x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, evalPoly, ih]

lemma mem_mpRadialEvalMRList {shId tag idx X a b rc W_r L q : ℕ}
    (hW_r : 0 < W_r) (hL : 0 < L) (hL27 : L ≤ 27) (hq : q < 13)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W_r : ℝ))
    (hok : checkMpRadialEval shId tag idx X a b = true) :
    let res := (mpRadialEvalMRList shId tag idx X rc W_r L).getD q ([], 0)
    res.1.length = L ∧ 0 ≤ res.2 ∧
    ∃ p : List ℝ, ListMR30 res.1 p ∧
      ∀ r ∈ Finset.Ico a b,
        |margPref (shellCapOfId shId) q (X - r) -
          evalPoly p (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤ (res.2 : ℝ) / (iScale30 : ℝ) := by
  have hWrr : (0 : ℝ) < (W_r : ℝ) := Nat.cast_pos.mpr hW_r
  have hv_le : ∀ r ∈ Finset.Ico a b, |((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)| ≤ 1 := fun r hr => by
    rw [abs_div, abs_of_pos hWrr, div_le_one hWrr]; exact hdist r hr
  unfold mpRadialEvalMRList checkMpRadialEval at *
  by_cases ht0 : (tag == 0) = true
  · simp only [ht0, ↓reduceIte] at hok ⊢
    have hXa : X ≤ a := of_decide_eq_true hok
    rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_replicate]
    refine ⟨by simp, le_rfl, List.replicate L 0, ?_, fun r hr => ?_⟩
    · refine ⟨by simp, fun i hi => by simp [mr30Mem_zero]⟩
    · rw [Finset.mem_Ico] at hr
      have hsub : X - r = 0 := by omega
      rw [hsub, evalPoly_replicate_zero]; simp [margPref]
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases ht1 : (tag == 1) = true
    · simp only [ht1, ↓reduceIte] at hok ⊢
      rcases of_decide_eq_true hok with ⟨hidx, hab, hN, hlo, hhi⟩
      set blk := margPrefCommonBlocks.getD idx (0, 0)
      have hside := mpCommon30_side_at hidx
      have hC46 : 46580 ≤ shellCapOfId shId := by unfold shellCapOfId; split_ifs <;> omega
      have hmp0 := mem_mpCommonEnds30 (C_sh := shellCapOfId shId) hC46 idx (by omega) q hq
      rw [← hside.2.1] at hmp0
      have hblk2 : blk.2 ≤ 46580 := hside.2.2.2
      have hlt := mem_margLtCBlockPoly30 (C_sh := shellCapOfId shId) (N₀ := blk.1) (W := blk.2 - blk.1) (q := q)
        (by omega) hside.1
      rcases hlt with ⟨cs, hcs, hlen, herr_nn, hap⟩
      have hWb : 0 < blk.2 - blk.1 := by omega
      have hWbr : (0 : ℝ) < ((blk.2 - blk.1 : ℕ) : ℝ) := Nat.cast_pos.mpr hWb
      have hpInt := mem_prefixIntegratePoly30 hWb hcs hlen hmp0
      set c0r : ℝ := ((X : ℝ) - (rc : ℝ) - (blk.1 : ℝ)) / ((blk.2 - blk.1 : ℕ) : ℝ)
      set c1r : ℝ := -(W_r : ℝ) / ((blk.2 - blk.1 : ℕ) : ℝ)
      have hc0 : mr30Mem (ibox30ToMR (IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (blk.1 : ℤ)) ((blk.2 - blk.1 : ℕ) : ℤ))) c0r := by
        apply ibox30ToMR_mem
        have h1 := IBox30.mem_ofRat ((X : ℤ) - (rc : ℤ) - (blk.1 : ℤ)) (by omega : (0 : ℤ) < ((blk.2 - blk.1 : ℕ) : ℤ))
        convert h1 using 1; dsimp [c0r]; push_cast; ring
      have hc1 : mr30Mem (ibox30ToMR (IBox30.ofRat (-(W_r : ℤ)) ((blk.2 - blk.1 : ℕ) : ℤ))) c1r := by
        apply ibox30ToMR_mem
        have h1 := IBox30.mem_ofRat (-(W_r : ℤ)) (by omega : (0 : ℤ) < ((blk.2 - blk.1 : ℕ) : ℤ))
        convert h1 using 1; dsimp [c1r]; push_cast; ring
      -- Unfold margLtCRadialMRList at q and match with margLtCBlockPoly30 + prefixIntegratePoly30
      have hget : (margLtCRadialMRList (mpCommonEnds30.getD idx []) blk.1 blk.2 X rc W_r L).getD q ([], 0) =
          let c0 := ibox30ToMR (IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (blk.1 : ℤ)) ((blk.2 - blk.1 : ℕ) : ℤ))
          let c1 := ibox30ToMR (IBox30.ofRat (-(W_r : ℤ)) ((blk.2 - blk.1 : ℕ) : ℤ))
          let pref := prefixIntegratePoly30 ((mpCommonEnds30.getD idx []).getD q (IBox30.ofInt 0)) (blk.2 - blk.1)
            (margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).1
          let comp := applyAffineMatMR (mkAffineMatMR c0 c1 26 L) L (pref.map ibox30ToMR)
          (comp.1, (margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 + comp.2) := by
        unfold margLtCRadialMRList margLtCBlockPoly30
        dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
        rw [midPowTable30MR_getD _ _ q hq, ibox30PowTable13MR_getD _ q hq]
        rw [prefixIntegratePoly30MR_eq _ _ _ (by simp [List.length_take])]
      rw [hget]
      dsimp only
      have hpref_len : (prefixIntegratePoly30 ((mpCommonEnds30.getD idx []).getD q (IBox30.ofInt 0)) (blk.2 - blk.1)
          (margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).1).length ≤ 27 :=
        (prefixIntegratePoly30_len_le ..).trans (by omega)
      have hcomp := applyAffineMatMR_mem hc0 hc1 (ListMR30.of_polyMem30 hpInt) (by simpa [List.length_map] using hpref_len) hL27
      rcases hcomp with ⟨hcomp_len, hcomp_nn, pOutR, hpOutMR, hpOutApp⟩
      refine ⟨hcomp_len, by omega, pOutR, hpOutMR, fun r hr => ?_⟩
      have hv := hv_le r hr
      have htri := abs_add_le
        (margPref (shellCapOfId shId) q (X - r) -
          evalPoly (prefixIntegratePolyReal (margPref (shellCapOfId shId) q blk.1) (blk.2 - blk.1) cs)
            (c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))))
        (evalPoly (prefixIntegratePolyReal (margPref (shellCapOfId shId) q blk.1) (blk.2 - blk.1) cs)
            (c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
          evalPoly pOutR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
      have h1 : |margPref (shellCapOfId shId) q (X - r) -
          evalPoly (prefixIntegratePolyReal (margPref (shellCapOfId shId) q blk.1) (blk.2 - blk.1) cs)
            (c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))| ≤
          ((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) / (iScale30 : ℝ) := by
        rw [Finset.mem_Ico] at hr
        have hN0 : blk.1 ≤ X - r := by omega
        have hN1 : X - r ≤ blk.2 := by omega
        have hps := prefix_sum_poly_approx26 hWb (fun j => margWeight (shellCapOfId shId) j * (trialCellMidpoint j : ℝ) ^ q) cs
          (by rw [← hcs.1]; exact hlen) hap hN0 hN1
        have harg : c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
            (((X - r - blk.1 : ℕ) : ℝ)) / ((blk.2 - blk.1 : ℕ) : ℝ) := by
          have hcast : ((X - r - blk.1 : ℕ) : ℝ) = (X : ℝ) - (r : ℝ) - (blk.1 : ℝ) := by
            have : (X - r - blk.1 : ℕ) + (blk.1 + r) = X := by omega
            have h2 : ((X - r - blk.1 : ℕ) : ℝ) + ((blk.1 + r : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast this
            push_cast at h2; linarith
          rw [hcast]; dsimp [c0r, c1r]; field_simp [hWbr.ne', hWrr.ne']; ring
        rw [harg, evalPoly_prefixIntegratePolyReal hWb]
        have hbd : ((X - r - blk.1 : ℕ) : ℝ) * (((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) /
            (((blk.2 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ))) ≤
            ((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) / (iScale30 : ℝ) := by
          have hle : ((X - r - blk.1 : ℕ) : ℝ) ≤ ((blk.2 - blk.1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : X - r - blk.1 ≤ blk.2 - blk.1)
          have he_nn : (0 : ℝ) ≤ ((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) := by exact_mod_cast herr_nn
          calc ((X - r - blk.1 : ℕ) : ℝ) * (((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) /
                (((blk.2 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ)))
              ≤ ((blk.2 - blk.1 : ℕ) : ℝ) * (((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) /
                (((blk.2 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ))) :=
                mul_le_mul_of_nonneg_right hle (by positivity)
            _ = ((margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).2 : ℝ) / (iScale30 : ℝ) := by field_simp [hWbr.ne']
        exact hps.trans hbd
      have h2 := hpOutApp (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) hv
      have hsub : margPref (shellCapOfId shId) q (X - r) - evalPoly pOutR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
          (margPref (shellCapOfId shId) q (X - r) -
            evalPoly (prefixIntegratePolyReal (margPref (shellCapOfId shId) q blk.1) (blk.2 - blk.1) cs)
              (c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))) +
          (evalPoly (prefixIntegratePolyReal (margPref (shellCapOfId shId) q blk.1) (blk.2 - blk.1) cs)
              (c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
            evalPoly pOutR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) := by ring
      rw [hsub]; push_cast; rw [add_div]; linarith
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases ht2 : (tag == 2) = true
      · simp only [ht2, ↓reduceIte] at hok ⊢
        rcases of_decide_eq_true hok with ⟨hsh, hidx, hab, hN, hlo, hhi⟩
        set C_sh := shellCapOfId shId
        set blk := (shellTailBlocks30 shId).getD idx (0, 0, 0, 0)
        have hside := mpTail30_side_at hsh hidx
        have hmp0 := mem_shellTailEnds30 shId idx hsh (by omega) q hq
        have hCeq : C_sh = (if shId == 0 then 68225 else if shId == 1 then 49152 else 46580) := rfl
        rw [← hCeq, ← hside.1] at hmp0
        have hWb : 0 < blk.2.1 - blk.1 := by omega
        have hWbr : (0 : ℝ) < ((blk.2.1 - blk.1 : ℕ) : ℝ) := Nat.cast_pos.mpr hWb
        set blkPoly := if blk.2.1 ≤ C_sh then margLtCBlockPoly30 blk.1 (blk.2.1 - blk.1) q
          else margMidBlockPoly30 C_sh blk.1 (blk.2.1 - blk.1) (IBox30.mk blk.2.2.1 blk.2.2.2) q
        have hblkPoly : ∃ cs : List ℝ, PolyMem30 blkPoly.1 cs ∧ blkPoly.1.length ≤ 26 ∧ 0 ≤ blkPoly.2 ∧
            ∀ t ∈ Finset.range (blk.2.1 - blk.1),
              |margWeight C_sh (blk.1 + t) * (trialCellMidpoint (blk.1 + t) : ℝ) ^ q -
                evalPoly cs ((t : ℝ) / ((blk.2.1 - blk.1 : ℕ) : ℝ))| ≤
                (blkPoly.2 : ℝ) / (((blk.2.1 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ)) := by
          dsimp [blkPoly]
          by_cases hleC : blk.2.1 ≤ C_sh
          · simp only [hleC, ↓reduceIte]
            have hleC' : ((shellTailBlocks30 shId).getD idx (0, 0, 0, 0)).2.1 ≤ C_sh := hleC
            have hs2 := hside.2.2
            simp only [← hCeq, hleC', ↓reduceIte] at hs2
            exact mem_margLtCBlockPoly30 (by omega) hs2
          · simp only [hleC, ↓reduceIte]
            have hleC' : ¬ ((shellTailBlocks30 shId).getD idx (0, 0, 0, 0)).2.1 ≤ C_sh := hleC
            have hs2 := hside.2.2
            simp only [← hCeq, hleC', ↓reduceIte] at hs2
            exact mem_margMidBlockPoly30 hs2.2 hs2.1
        rcases hblkPoly with ⟨cs, hcs, hlen, herr_nn, hap⟩
        have hpInt := mem_prefixIntegratePoly30 hWb hcs hlen hmp0
        set c0r : ℝ := ((X : ℝ) - (rc : ℝ) - (blk.1 : ℝ)) / ((blk.2.1 - blk.1 : ℕ) : ℝ)
        set c1r : ℝ := -(W_r : ℝ) / ((blk.2.1 - blk.1 : ℕ) : ℝ)
        have hc0 : mr30Mem (ibox30ToMR (IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (blk.1 : ℤ)) ((blk.2.1 - blk.1 : ℕ) : ℤ))) c0r := by
          apply ibox30ToMR_mem
          have h1 := IBox30.mem_ofRat ((X : ℤ) - (rc : ℤ) - (blk.1 : ℤ)) (by omega : (0 : ℤ) < ((blk.2.1 - blk.1 : ℕ) : ℤ))
          convert h1 using 1; dsimp [c0r]; push_cast; ring
        have hc1 : mr30Mem (ibox30ToMR (IBox30.ofRat (-(W_r : ℤ)) ((blk.2.1 - blk.1 : ℕ) : ℤ))) c1r := by
          apply ibox30ToMR_mem
          have h1 := IBox30.mem_ofRat (-(W_r : ℤ)) (by omega : (0 : ℤ) < ((blk.2.1 - blk.1 : ℕ) : ℤ))
          convert h1 using 1; dsimp [c1r]; push_cast; ring
        have hget : (if blk.2.1 ≤ C_sh then
            margLtCRadialMRList ((shellTailEnds30 shId).getD idx []) blk.1 blk.2.1 X rc W_r L
          else
            margMidRadialMRList ((shellTailEnds30 shId).getD idx []) C_sh blk.1 blk.2.1 X rc W_r L
              (IBox30.mk blk.2.2.1 blk.2.2.2)).getD q ([], 0) =
            let c0 := ibox30ToMR (IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (blk.1 : ℤ)) ((blk.2.1 - blk.1 : ℕ) : ℤ))
            let c1 := ibox30ToMR (IBox30.ofRat (-(W_r : ℤ)) ((blk.2.1 - blk.1 : ℕ) : ℤ))
            let pref := prefixIntegratePoly30 (((shellTailEnds30 shId).getD idx []).getD q (IBox30.ofInt 0))
              (blk.2.1 - blk.1) blkPoly.1
            let comp := applyAffineMatMR (mkAffineMatMR c0 c1 26 L) L (pref.map ibox30ToMR)
            (comp.1, blkPoly.2 + comp.2) := by
          by_cases hleC : blk.2.1 ≤ C_sh
          · simp only [hleC, ↓reduceIte, blkPoly]
            unfold margLtCRadialMRList margLtCBlockPoly30
            dsimp only
            rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
            rw [midPowTable30MR_getD _ _ q hq, ibox30PowTable13MR_getD _ q hq]
            rw [prefixIntegratePoly30MR_eq _ _ _ (by simp [List.length_take])]
          · simp only [hleC, ↓reduceIte, blkPoly]
            unfold margMidRadialMRList margMidBlockPoly30
            dsimp only
            rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
            rw [midPowTable30MR_getD _ _ q hq]
            rw [prefixIntegratePoly30MR_eq _ _ _ (by unfold p30ProdTrunc; simp [List.length_take])]
        rw [hget]
        dsimp only
        have hpref_len : (prefixIntegratePoly30 (((shellTailEnds30 shId).getD idx []).getD q (IBox30.ofInt 0))
            (blk.2.1 - blk.1) blkPoly.1).length ≤ 27 :=
          (prefixIntegratePoly30_len_le ..).trans (by omega)
        have hcomp := applyAffineMatMR_mem hc0 hc1 (ListMR30.of_polyMem30 hpInt) (by simpa [List.length_map] using hpref_len) hL27
        rcases hcomp with ⟨hcomp_len, hcomp_nn, pOutR, hpOutMR, hpOutApp⟩
        refine ⟨hcomp_len, by omega, pOutR, hpOutMR, fun r hr => ?_⟩
        have hv := hv_le r hr
        have htri := abs_add_le
          (margPref C_sh q (X - r) -
            evalPoly (prefixIntegratePolyReal (margPref C_sh q blk.1) (blk.2.1 - blk.1) cs)
              (c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))))
          (evalPoly (prefixIntegratePolyReal (margPref C_sh q blk.1) (blk.2.1 - blk.1) cs)
              (c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
            evalPoly pOutR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
        have h1 : |margPref C_sh q (X - r) -
            evalPoly (prefixIntegratePolyReal (margPref C_sh q blk.1) (blk.2.1 - blk.1) cs)
              (c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))| ≤
            (blkPoly.2 : ℝ) / (iScale30 : ℝ) := by
          rw [Finset.mem_Ico] at hr
          have hN0 : blk.1 ≤ X - r := by omega
          have hN1 : X - r ≤ blk.2.1 := by omega
          have hps := prefix_sum_poly_approx26 hWb (fun j => margWeight C_sh j * (trialCellMidpoint j : ℝ) ^ q) cs
            (by rw [← hcs.1]; exact hlen) hap hN0 hN1
          have harg : c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
              (((X - r - blk.1 : ℕ) : ℝ)) / ((blk.2.1 - blk.1 : ℕ) : ℝ) := by
            have hcast : ((X - r - blk.1 : ℕ) : ℝ) = (X : ℝ) - (r : ℝ) - (blk.1 : ℝ) := by
              have : (X - r - blk.1 : ℕ) + (blk.1 + r) = X := by omega
              have h2 : ((X - r - blk.1 : ℕ) : ℝ) + ((blk.1 + r : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast this
              push_cast at h2; linarith
            rw [hcast]; dsimp [c0r, c1r]; field_simp [hWbr.ne', hWrr.ne']; ring
          rw [harg, evalPoly_prefixIntegratePolyReal hWb]
          have hbd : ((X - r - blk.1 : ℕ) : ℝ) * ((blkPoly.2 : ℝ) /
              (((blk.2.1 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ))) ≤
              (blkPoly.2 : ℝ) / (iScale30 : ℝ) := by
            have hle : ((X - r - blk.1 : ℕ) : ℝ) ≤ ((blk.2.1 - blk.1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : X - r - blk.1 ≤ blk.2.1 - blk.1)
            have he_nn : (0 : ℝ) ≤ (blkPoly.2 : ℝ) := by exact_mod_cast herr_nn
            calc ((X - r - blk.1 : ℕ) : ℝ) * ((blkPoly.2 : ℝ) /
                  (((blk.2.1 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ)))
                ≤ ((blk.2.1 - blk.1 : ℕ) : ℝ) * ((blkPoly.2 : ℝ) /
                  (((blk.2.1 - blk.1 : ℕ) : ℝ) * (iScale30 : ℝ))) :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
              _ = (blkPoly.2 : ℝ) / (iScale30 : ℝ) := by field_simp [hWbr.ne']
          exact hps.trans hbd
        have h2 := hpOutApp (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) hv
        have hsub : margPref C_sh q (X - r) - evalPoly pOutR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
            (margPref C_sh q (X - r) -
              evalPoly (prefixIntegratePolyReal (margPref C_sh q blk.1) (blk.2.1 - blk.1) cs)
                (c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))) +
            (evalPoly (prefixIntegratePolyReal (margPref C_sh q blk.1) (blk.2.1 - blk.1) cs)
                (c0r + c1r * (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) -
              evalPoly pOutR (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) := by ring
        rw [hsub]; push_cast; rw [add_div]; linarith
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have h3 := mem_mpRadialEval30 hW_r hq (by
          unfold checkMpRadialEval
          simp only [ht0, ht1, ht2, Bool.false_eq_true, ↓reduceIte]
          exact hok : checkMpRadialEval shId tag idx X a b = true)
        unfold mpRadialEval30 at h3
        simp only [ht0, ht1, ht2, Bool.false_eq_true, ↓reduceIte] at h3
        rcases h3 with ⟨p3, hp3, herr3, happ3⟩
        rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
        rcases hp3 with ⟨hp3L, hp3M⟩
        cases p3 with
        | nil => simp at hp3L
        | cons c0 cs =>
            cases cs with
            | cons _ _ => simp at hp3L
            | nil =>
                have hc0M : mr30Mem (ibox30ToMR ((mpTailEnds30_2.getD 14 []).getD q (IBox30.ofInt 0))) c0 :=
                  ibox30ToMR_mem (hp3M 0 (by simp))
                refine ⟨by simp; omega, herr3, c0 :: List.replicate (L - 1) 0, ?_, fun r hr => ?_⟩
                · refine ⟨by simp, fun i hi => ?_⟩
                  cases i with
                  | zero => simpa using hc0M
                  | succ i => simp [mr30Mem_zero]
                · have hEv : evalPoly (c0 :: List.replicate (L - 1) 0) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
                      evalPoly [c0] (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) := by
                    simp [evalPoly, evalPoly_replicate_zero]
                  rw [hEv]; exact happ3 r hr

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

def shellPolyTruncBoxDataMR (shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L : ℕ) :
    List (List IBox × ℤ × ℤ) :=
  let bList := mpRadialEvalMRList shId tagB idxB B_sh rc W_r L
  let aList := mpRadialEvalMRList shId tagA idxA A_sh rc W_r L
  let mpDiffs : List (List (ℤ × ℤ) × ℤ) :=
    (List.range 13).map (fun q =>
      let bRes := bList.getD q ([], 0)
      let aRes := aList.getD q ([], 0)
      (mr30PolySub bRes.1 aRes.1, bRes.2 + aRes.2))
  let mpDiffPolys := mpDiffs.map Prod.fst
  let u0 := ibox30ToMR (IBox30.ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656))
  let u1 := ibox30ToMR (IBox30.ofRat ((W_r : ℤ) * 2742997) 258046918656)
  let uPows := uPowTableMRAux u0 u1 7 [mr30One]
  let uA := IBox30.ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let uB := IBox30.ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let bm : IBox30 := ⟨0, intMaxFast uA.absHi uB.absHi⟩
  (List.finRange 11).map (fun s =>
    let res := shellKernelPolyMR s uPows mpDiffPolys L
    let pBox := res.1.map mr30ToIBox
    let err := IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi + res.2)
    let kMax := (pBox.map IBox.absHi).sum + err
    (pBox, err, kMax))

lemma shellPolyTruncBoxDataMR_len (shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L : ℕ) :
    (shellPolyTruncBoxDataMR shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).length = 11 := by
  simp [shellPolyTruncBoxDataMR]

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
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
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
          have hprod := mr30PolyMulTrunc_mem huR hqSumMR (by simp [qSum])
          rcases hprod with ⟨hpLen, hpErr_nn, prodR, hprodMR, hprodApp⟩
          rcases mr30PolyAdd_mem hpR1 hprodMR (by omega) with ⟨sumR, hsumMR, hsumEv⟩
          refine ⟨by simp [mr30PolyAdd, hL1, hpLen], by omega, sumR, hsumMR, fun r hv => ?_⟩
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
        unfold IBox30.ofInt
        have hs := iScale30_pos
        exact ⟨by omega, by omega⟩
    | succ k ih =>
        exact ibox30_mulFast_nonneg_mr ih.1 ih.2 hbm0.1 hbm0.2
  have hq_nn : ∀ k : ℕ, 0 ≤ ((List.range 13).foldl (fun qAcc q =>
      let c := shellKernelCoeff s k q
      if c == 0 then qAcc
      else
        let ca := if c < 0 then -c else c
        qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (errs q))))
      (IBox30.ofInt 0)).lo ∧
      0 ≤ ((List.range 13).foldl (fun qAcc q =>
      let c := shellKernelCoeff s k q
      if c == 0 then qAcc
      else
        let ca := if c < 0 then -c else c
        qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (errs q))))
      (IBox30.ofInt 0)).hi := by
    intro k
    have haux : ∀ n ≤ 13, 0 ≤ ((List.range n).foldl (fun qAcc q =>
        let c := shellKernelCoeff s k q
        if c == 0 then qAcc
        else
          let ca := if c < 0 then -c else c
          qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (errs q))))
        (IBox30.ofInt 0)).lo ∧
        0 ≤ ((List.range n).foldl (fun qAcc q =>
        let c := shellKernelCoeff s k q
        if c == 0 then qAcc
        else
          let ca := if c < 0 then -c else c
          qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (errs q))))
        (IBox30.ofInt 0)).hi := by
      intro n hn
      induction n with
      | zero =>
          change 0 ≤ (IBox30.ofInt 0).lo ∧ 0 ≤ (IBox30.ofInt 0).hi
          unfold IBox30.ofInt; exact ⟨by omega, by omega⟩
      | succ n ih =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases ih (by omega) with ⟨h1, h2⟩
          dsimp only
          split_ifs with hc
          · exact ⟨h1, h2⟩
          · set ca := if shellKernelCoeff s k n < 0 then -(shellKernelCoeff s k n) else shellKernelCoeff s k n
            have hca : 0 ≤ ca := by dsimp [ca]; split_ifs <;> omega
            have hrat : 0 ≤ (IBox30.ofRat ca 10000000000).lo ∧ 0 ≤ (IBox30.ofRat ca 10000000000).hi := by
              unfold IBox30.ofRat
              dsimp only
              have hs := iScale30_pos
              have hprod : 0 ≤ ca * iScale30 := mul_nonneg hca hs.le
              have hlo_nn : 0 ≤ ca * iScale30 / 10000000000 := Int.ediv_nonneg hprod (by decide)
              have hhi_nn : 0 ≤ (ca * iScale30 + (10000000000 - 1)) / 10000000000 :=
                Int.ediv_nonneg (add_nonneg hprod (by decide)) (by decide)
              exact ⟨hlo_nn, hhi_nn⟩
            have hm := ibox30_mulFast_nonneg_mr hrat.1 hrat.2 le_rfl (herrQ_nn n (by omega))
            unfold IBox30.add; dsimp only; exact ⟨by omega, by omega⟩
    exact haux 13 le_rfl
  have houter : ∀ n, 0 ≤ ((List.range n).foldl (fun acc k =>
      let qErr := (List.range 13).foldl (fun qAcc q =>
        let c := shellKernelCoeff s k q
        if c == 0 then qAcc
        else
          let ca := if c < 0 then -c else c
          qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (errs q))))
        (IBox30.ofInt 0)
      acc.add ((bm.pow k).mulFast qErr)) (IBox30.ofInt 0)).lo ∧
      0 ≤ ((List.range n).foldl (fun acc k =>
      let qErr := (List.range 13).foldl (fun qAcc q =>
        let c := shellKernelCoeff s k q
        if c == 0 then qAcc
        else
          let ca := if c < 0 then -c else c
          qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (errs q))))
        (IBox30.ofInt 0)
      acc.add ((bm.pow k).mulFast qErr)) (IBox30.ofInt 0)).hi := by
    intro n
    induction n with
    | zero =>
        change 0 ≤ (IBox30.ofInt 0).lo ∧ 0 ≤ (IBox30.ofInt 0).hi
        unfold IBox30.ofInt; exact ⟨by omega, by omega⟩
    | succ n ih =>
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        have hm := ibox30_mulFast_nonneg_mr (hpow_nn n).1 (hpow_nn n).2 (hq_nn n).1 (hq_nn n).2
        unfold IBox30.add; dsimp only; exact ⟨by omega, by omega⟩
  exact (houter 7).2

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
      dsimp [mpDiffPolys]
      rw [List.getD_eq_getElem _ _ (by simp [mpDiffs, hq]), List.getElem_map,
          List.getD_eq_getElem _ _ (by simp [mpDiffs, hq])]
    rw [hgetP, hgetD]
    dsimp only
    refine ⟨dR, by simp [mr30PolySub, hBL, hAL], hdR, by omega, fun r hr => ?_⟩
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
    exact ⟨by change ((0 : ℤ) : ℝ) / (iScale30 : ℝ) ≤ _; simp [abs_nonneg], habs.trans hmax⟩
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
    exact shellKernelPolyMR_mem s hW_r huPows (by simp [mpDiffPolys, mpDiffs]) (fun q hq => by
      dsimp [mpDiffR']; simp only [hq, ↓reduceDIte]
      exact ⟨(hmpDiffR q hq).1, (hmpDiffR q hq).2.1⟩)
  choose pR hpR using fun s : Fin 11 => (hsk s).2.2
  refine ⟨pR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have hget : (shellPolyTruncBoxDataMR shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).getD s.1 ([], 0, 0) =
        let res := shellKernelPolyMR s uPows mpDiffPolys L
        let pBox := res.1.map mr30ToIBox
        let err := IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi + res.2)
        (pBox, err, (pBox.map IBox.absHi).sum + err) := by
      unfold shellPolyTruncBoxDataMR
      dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_finRange]
      rfl
    rw [hget]; dsimp only; simp [(hsk s).1]
  · intro s
    have hget : (shellPolyTruncBoxDataMR shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).getD s.1 ([], 0, 0) =
        let res := shellKernelPolyMR s uPows mpDiffPolys L
        let pBox := res.1.map mr30ToIBox
        let err := IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi + res.2)
        (pBox, err, (pBox.map IBox.absHi).sum + err) := by
      unfold shellPolyTruncBoxDataMR; dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_finRange]; rfl
    rw [hget]; dsimp only; exact (hpR s).1.to_polyMem
  · intro s
    have hget : (shellPolyTruncBoxDataMR shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).getD s.1 ([], 0, 0) =
        let res := shellKernelPolyMR s uPows mpDiffPolys L
        let pBox := res.1.map mr30ToIBox
        let err := IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi + res.2)
        (pBox, err, (pBox.map IBox.absHi).sum + err) := by
      unfold shellPolyTruncBoxDataMR; dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_finRange]; rfl
    rw [hget]; dsimp only
    apply IBox30.errToIBox_nonneg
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
      change 0 ≤ intMaxFast uA.absHi uB.absHi
      rw [intMaxFast_eq]
      exact le_max_of_le_left h1z
    have hacc_nn : 0 ≤ (shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi :=
      shellKernelErrAcc_hi_nonneg s bm (fun q => (mpDiffs.getD q ([], 0)).2)
        ⟨le_rfl, hbm_hi_nn⟩ (fun q hq => (hmpDiffR q hq).2.2.1)
    have h2 := (hsk s).2.1
    omega
  · intro s
    have hget : (shellPolyTruncBoxDataMR shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).getD s.1 ([], 0, 0) =
        let res := shellKernelPolyMR s uPows mpDiffPolys L
        let pBox := res.1.map mr30ToIBox
        let err := IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi + res.2)
        (pBox, err, (pBox.map IBox.absHi).sum + err) := by
      unfold shellPolyTruncBoxDataMR; dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_finRange]; rfl
    rw [hget]; dsimp only
    have hsum_nn : 0 ≤ (((shellKernelPolyMR s uPows mpDiffPolys L).1.map mr30ToIBox).map IBox.absHi).sum := by
      have hpM := (hpR s).1.to_polyMem
      rcases hpM with ⟨hlen, hmem⟩
      have haux : ∀ (bs : List IBox) (rs : List ℝ), PolyMem bs rs → 0 ≤ (bs.map IBox.absHi).sum := by
        intro bs rs hpm
        rcases hpm with ⟨hl, hm⟩
        induction bs generalizing rs with
        | nil => simp
        | cons b bs ih =>
            cases rs with
            | nil => simp at hl
            | cons r rs =>
                simp only [List.map_cons, List.sum_cons]
                have hb0 : 0 ≤ b.absHi := by
                  have h1 := IBox.abs_le_absHi (hm 0 (by simp))
                  have h2 : (0 : ℝ) ≤ (b.absHi : ℝ) / (iScale : ℝ) := (abs_nonneg r).trans h1
                  have h3 : (0 : ℝ) ≤ (b.absHi : ℝ) := by
                    have := (div_nonneg_iff.mp h2)
                    rcases this with ⟨h, _⟩ | ⟨_, h⟩
                    · exact h
                    · linarith [iScale_pos]
                  exact_mod_cast h3
                have htail := ih rs (by simpa using hl) (fun i hi => by simpa using hm (i + 1) (by simp; omega))
                omega
      exact haux _ _ ⟨hlen, hmem⟩
    have herr_nn : 0 ≤ IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi +
        (shellKernelPolyMR s uPows mpDiffPolys L).2) := by
      -- reuse proof from goal 3
      have h0mem : bm.mem 0 := ⟨by simp [bm], by
        have huA_m : uA.mem (radialU a - (trialMesh : ℝ) / 2) := by
          have h1 := IBox30.mem_ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656)
            (by decide : (0 : ℤ) < 10 * 258046918656)
          convert h1 using 1; unfold radialU trialMesh; push_cast; ring
        have h1 : (0 : ℝ) ≤ (uA.absHi : ℝ) / (iScale30 : ℝ) := (abs_nonneg _).trans (IBox30.abs_le_absHi huA_m)
        have h2 : (uA.absHi : ℝ) / (iScale30 : ℝ) ≤ (intMaxFast uA.absHi uB.absHi : ℝ) / (iScale30 : ℝ) := by
          rw [intMaxFast_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left uA.absHi uB.absHi) iScale30_real_pos.le
        exact h1.trans h2⟩
      apply IBox30.errToIBox_nonneg
      have hbm0 : 0 ≤ bm.lo ∧ 0 ≤ bm.hi := by
        have h1 := h0mem.2
        have h2 : (0 : ℝ) ≤ (bm.hi : ℝ) := by
          rcases div_nonneg_iff.mp h1 with ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · linarith [iScale30_real_pos]
        exact ⟨le_rfl, by exact_mod_cast h2⟩
      have herrQ_nn : ∀ q < 13, 0 ≤ (mpDiffs.getD q ([], 0)).2 := fun q hq => (hmpDiffR q hq).2.2.1
      unfold shellKernelErrAcc
      have hmul_nn : ∀ x y : IBox30, 0 ≤ x.lo → 0 ≤ x.hi → 0 ≤ y.lo → 0 ≤ y.hi →
          0 ≤ (x.mulFast y).lo ∧ 0 ≤ (x.mulFast y).hi := by
        intro x y hx1 hx2 hy1 hy2
        unfold IBox30.mulFast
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
      have hpow_nn : ∀ k : ℕ, 0 ≤ (bm.pow k).lo ∧ 0 ≤ (bm.pow k).hi := by
        intro k; induction k with
        | zero => exact ⟨le_of_lt (by unfold IBox30.ofInt; have := iScale30_pos; omega),
                         le_of_lt (by unfold IBox30.ofInt; have := iScale30_pos; omega)⟩
        | succ k ih => exact hmul_nn _ _ ih.1 ih.2 hbm0.1 hbm0.2
      have hq_nn : ∀ k : ℕ, 0 ≤ ((List.range 13).foldl (fun qAcc q =>
          let c := shellKernelCoeff s k q
          if c == 0 then qAcc
          else
            let ca := if c < 0 then -c else c
            qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
          (IBox30.ofInt 0)).lo ∧
          0 ≤ ((List.range 13).foldl (fun qAcc q =>
          let c := shellKernelCoeff s k q
          if c == 0 then qAcc
          else
            let ca := if c < 0 then -c else c
            qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
          (IBox30.ofInt 0)).hi := by
        intro k
        have haux : ∀ n ≤ 13, 0 ≤ ((List.range n).foldl (fun qAcc q =>
            let c := shellKernelCoeff s k q
            if c == 0 then qAcc
            else
              let ca := if c < 0 then -c else c
              qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
            (IBox30.ofInt 0)).lo ∧
            0 ≤ ((List.range n).foldl (fun qAcc q =>
            let c := shellKernelCoeff s k q
            if c == 0 then qAcc
            else
              let ca := if c < 0 then -c else c
              qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
            (IBox30.ofInt 0)).hi := by
          intro n hn; induction n with
          | zero => simp [IBox30.ofInt]
          | succ n ih =>
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              rcases ih (by omega) with ⟨h1, h2⟩
              dsimp only
              split_ifs with hc
              · exact ⟨h1, h2⟩
              · have hca : 0 ≤ (if shellKernelCoeff s k n < 0 then -(shellKernelCoeff s k n) else shellKernelCoeff s k n) := by
                  split_ifs <;> omega
                have hrat : 0 ≤ (IBox30.ofRat (if shellKernelCoeff s k n < 0 then -(shellKernelCoeff s k n) else shellKernelCoeff s k n) 10000000000).lo ∧
                    0 ≤ (IBox30.ofRat (if shellKernelCoeff s k n < 0 then -(shellKernelCoeff s k n) else shellKernelCoeff s k n) 10000000000).hi := by
                  unfold IBox30.ofRat
                  have hs := iScale30_pos
                  exact ⟨Int.ediv_nonneg (mul_nonneg hca hs.le) (by decide),
                         Int.ediv_nonneg (by nlinarith) (by decide)⟩
                have hm := hmul_nn _ _ hrat.1 hrat.2 le_rfl (herrQ_nn n (by omega))
                unfold IBox30.add; exact ⟨by omega, by omega⟩
        exact haux 13 le_rfl
      have houter : ∀ n, 0 ≤ ((List.range n).foldl (fun acc k =>
          let qErr := (List.range 13).foldl (fun qAcc q =>
            let c := shellKernelCoeff s k q
            if c == 0 then qAcc
            else
              let ca := if c < 0 then -c else c
              qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
            (IBox30.ofInt 0)
          acc.add ((bm.pow k).mulFast qErr)) (IBox30.ofInt 0)).lo ∧
          0 ≤ ((List.range n).foldl (fun acc k =>
          let qErr := (List.range 13).foldl (fun qAcc q =>
            let c := shellKernelCoeff s k q
            if c == 0 then qAcc
            else
              let ca := if c < 0 then -c else c
              qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
            (IBox30.ofInt 0)
          acc.add ((bm.pow k).mulFast qErr)) (IBox30.ofInt 0)).hi := by
        intro n; induction n with
        | zero => simp [IBox30.ofInt]
        | succ n ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only
            have hm := hmul_nn _ _ (hpow_nn n).1 (hpow_nn n).2 (hq_nn n).1 (hq_nn n).2
            unfold IBox30.add; exact ⟨by omega, by omega⟩
      have := (houter 7).2; have := (hsk s).2.1; omega
    omega
  · intro s r hr
    have hget : (shellPolyTruncBoxDataMR shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).getD s.1 ([], 0, 0) =
        let res := shellKernelPolyMR s uPows mpDiffPolys L
        let pBox := res.1.map mr30ToIBox
        let err := IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi + res.2)
        (pBox, err, (pBox.map IBox.absHi).sum + err) := by
      unfold shellPolyTruncBoxDataMR; dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_finRange]; rfl
    rw [hget]; dsimp only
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
          (∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
            evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) =
          (radialU r - (trialMesh : ℝ) / 2) ^ k *
          (∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
            ((margPref (shellCapOfId shId) q (B_sh - r) - margPref (shellCapOfId shId) q (A_sh - r)) -
              evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))) := by
        rw [mul_div_assoc, Finset.sum_div, ← mul_sub, ← Finset.sum_sub_distrib]
        apply congrArg ((radialU r - (trialMesh : ℝ) / 2) ^ k * ·)
        exact Finset.sum_congr rfl fun q _ => by rw [mul_div_right_comm, ← mul_sub]
      rw [hrew, abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg _) k)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      have hq' := Finset.mem_range.mp hq
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000000000)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp [mpDiffR']; simp only [hq', ↓reduceDIte]
      exact (hmpDiffR q hq').2.2.2 r hr
    have hacc_mem : (shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).mem
        (∑ k ∈ Finset.range 7, |radialU r - (trialMesh : ℝ) / 2| ^ k *
          ∑ q ∈ Finset.range 13, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
            (((mpDiffs.getD q ([], 0)).2 : ℝ) / (iScale30 : ℝ))) := by
      unfold shellKernelErrAcc
      have hbm := hbm_mem r hr
      have hq_mem : ∀ k : ℕ, ((List.range 13).foldl (fun qAcc q =>
          let c := shellKernelCoeff s k q
          if c == 0 then qAcc
          else
            let ca := if c < 0 then -c else c
            qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
          (IBox30.ofInt 0)).mem
          (∑ q ∈ Finset.range 13, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
            (((mpDiffs.getD q ([], 0)).2 : ℝ) / (iScale30 : ℝ))) := by
        intro k
        have haux : ∀ n ≤ 13, ((List.range n).foldl (fun qAcc q =>
            let c := shellKernelCoeff s k q
            if c == 0 then qAcc
            else
              let ca := if c < 0 then -c else c
              qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
            (IBox30.ofInt 0)).mem
            (∑ q ∈ Finset.range n, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
              (((mpDiffs.getD q ([], 0)).2 : ℝ) / (iScale30 : ℝ))) := by
          intro n hn; induction n with
          | zero => simpa using IBox30.mem_ofInt 0
          | succ n ih =>
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
              dsimp only
              by_cases hc : shellKernelCoeff s k n = 0
              · have hb : (shellKernelCoeff s k n == 0) = true := beq_iff_eq.mpr hc
                simp only [hb, ↓reduceIte, hc, Int.cast_zero, abs_zero, zero_div, zero_mul, add_zero]
                exact ih (by omega)
              · have hb : (shellKernelCoeff s k n == 0) = false := beq_false_of_ne hc
                simp only [hb, Bool.false_eq_true, ↓reduceIte]
                apply IBox30.mem_add (ih (by omega))
                apply IBox30.mem_mulFast
                · have h1 := IBox30.mem_ofRat (if shellKernelCoeff s k n < 0 then -(shellKernelCoeff s k n) else shellKernelCoeff s k n)
                    (by decide : (0 : ℤ) < 10000000000)
                  have habs : ((if shellKernelCoeff s k n < 0 then -(shellKernelCoeff s k n) else shellKernelCoeff s k n : ℤ) : ℝ) =
                      |(shellKernelCoeff s k n : ℝ)| := by
                    split_ifs with hlt
                    · rw [Int.cast_neg, abs_of_neg (by exact_mod_cast hlt)]
                    · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ shellKernelCoeff s k n by omega))]
                  simpa [habs] using h1
                · refine ⟨by simp; exact div_nonneg (by exact_mod_cast (hmpDiffR n (by omega)).2.2.1) iScale30_real_pos.le, le_rfl⟩
        exact haux 13 le_rfl
      have houter : ∀ n, ((List.range n).foldl (fun acc k =>
          let qErr := (List.range 13).foldl (fun qAcc q =>
            let c := shellKernelCoeff s k q
            if c == 0 then qAcc
            else
              let ca := if c < 0 then -c else c
              qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
            (IBox30.ofInt 0)
          acc.add ((bm.pow k).mulFast qErr)) (IBox30.ofInt 0)).mem
          (∑ k ∈ Finset.range n, |radialU r - (trialMesh : ℝ) / 2| ^ k *
            ∑ q ∈ Finset.range 13, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
              (((mpDiffs.getD q ([], 0)).2 : ℝ) / (iScale30 : ℝ))) := by
        intro n; induction n with
        | zero => simpa using IBox30.mem_ofInt 0
        | succ n ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
            dsimp only
            exact IBox30.mem_add ih (IBox30.mem_mulFast (IBox30.mem_pow hbm n) (hq_mem n))
      exact houter 7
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
      rw [hsub]; push_cast; rw [add_div]
      linarith [htri, hsk_raw, hacc_mem.2, h2]
    exact hle30.trans (IBox30.errToIBox_ge _)
  · intro s r hr
    have hget : (shellPolyTruncBoxDataMR shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).getD s.1 ([], 0, 0) =
        let res := shellKernelPolyMR s uPows mpDiffPolys L
        let pBox := res.1.map mr30ToIBox
        let err := IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi + res.2)
        (pBox, err, (pBox.map IBox.absHi).sum + err) := by
      unfold shellPolyTruncBoxDataMR; dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_finRange]; rfl
    rw [hget]; dsimp only
    have hpM := (hpR s).1.to_polyMem
    have hpBound : |evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
        ((((shellKernelPolyMR s uPows mpDiffPolys L).1.map mr30ToIBox).map IBox.absHi).sum : ℝ) / (iScale : ℝ) := by
      have hv := hv_le r hr
      rw [evalPoly_eq_sum_mr]
      rcases hpM with ⟨hlen, hmem⟩
      have haux : ∀ (bs : List IBox) (rs : List ℝ) (v : ℝ), |v| ≤ 1 → PolyMem bs rs →
          |∑ k ∈ Finset.range rs.length, (rs.getD k 0) * v ^ k| ≤
            ((bs.map IBox.absHi).sum : ℝ) / (iScale : ℝ) := by
        intro bs rs v hv hpm
        rcases hpm with ⟨hl, hm⟩
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsum_eq : ((bs.map IBox.absHi).sum : ℝ) / (iScale : ℝ) =
            ∑ k ∈ Finset.range rs.length, ((bs.getD k (IBox.ofInt 0)).absHi : ℝ) / (iScale : ℝ) := by
          rw [← Finset.sum_div, ← hl]
          congr 1
          clear hm hl hv rs v
          induction bs with
          | nil => simp
          | cons b bs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Int.cast_add]
              rw [Finset.sum_range_succ', List.getD_cons_zero]
              simp only [List.getD_cons_succ]
              rw [ih]; ring
        rw [hsum_eq]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [abs_mul, abs_pow, List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (hl.symm ▸ hk')]
        have h1 := IBox.abs_le_absHi (hm k (hl.symm ▸ hk'))
        have h2 : |v| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
        calc |rs[k]| * |v| ^ k ≤ |rs[k]| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = |rs[k]| := mul_one _
          _ ≤ ((bs[k]'(hl.symm ▸ hk')).absHi : ℝ) / (iScale : ℝ) := h1
      exact haux _ _ _ hv ⟨hlen, hmem⟩
    have happ : |trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
        evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))| ≤
        ((IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi +
          (shellKernelPolyMR s uPows mpDiffPolys L).2) : ℤ) : ℝ) / (iScale : ℝ) := by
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
            (∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
              evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) =
            (radialU r - (trialMesh : ℝ) / 2) ^ k *
            (∑ q ∈ Finset.range 13, ((shellKernelCoeff s k q : ℝ) / 10000000000) *
              ((margPref (shellCapOfId shId) q (B_sh - r) - margPref (shellCapOfId shId) q (A_sh - r)) -
                evalPoly (mpDiffR' q) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))) := by
          rw [mul_div_assoc, Finset.sum_div, ← mul_sub, ← Finset.sum_sub_distrib]
          apply congrArg ((radialU r - (trialMesh : ℝ) / 2) ^ k * ·)
          exact Finset.sum_congr rfl fun q _ => by rw [mul_div_right_comm, ← mul_sub]
        rw [hrew, abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg _) k)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        have hq' := Finset.mem_range.mp hq
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000000000)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp [mpDiffR']; simp only [hq', ↓reduceDIte]
        exact (hmpDiffR q hq').2.2.2 r hr
      have hacc_mem : (shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).mem
          (∑ k ∈ Finset.range 7, |radialU r - (trialMesh : ℝ) / 2| ^ k *
            ∑ q ∈ Finset.range 13, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
              (((mpDiffs.getD q ([], 0)).2 : ℝ) / (iScale30 : ℝ))) := by
        unfold shellKernelErrAcc
        have hbm := hbm_mem r hr
        have hq_mem : ∀ k : ℕ, ((List.range 13).foldl (fun qAcc q =>
            let c := shellKernelCoeff s k q
            if c == 0 then qAcc
            else
              let ca := if c < 0 then -c else c
              qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
            (IBox30.ofInt 0)).mem
            (∑ q ∈ Finset.range 13, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
              (((mpDiffs.getD q ([], 0)).2 : ℝ) / (iScale30 : ℝ))) := by
          intro k
          have haux : ∀ n ≤ 13, ((List.range n).foldl (fun qAcc q =>
              let c := shellKernelCoeff s k q
              if c == 0 then qAcc
              else
                let ca := if c < 0 then -c else c
                qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
              (IBox30.ofInt 0)).mem
              (∑ q ∈ Finset.range n, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
                (((mpDiffs.getD q ([], 0)).2 : ℝ) / (iScale30 : ℝ))) := by
            intro n hn; induction n with
            | zero => simpa using IBox30.mem_ofInt 0
            | succ n ih =>
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
                dsimp only
                by_cases hc : shellKernelCoeff s k n = 0
                · have hb : (shellKernelCoeff s k n == 0) = true := beq_iff_eq.mpr hc
                  simp only [hb, ↓reduceIte, hc, Int.cast_zero, abs_zero, zero_div, zero_mul, add_zero]
                  exact ih (by omega)
                · have hb : (shellKernelCoeff s k n == 0) = false := beq_false_of_ne hc
                  simp only [hb, Bool.false_eq_true, ↓reduceIte]
                  apply IBox30.mem_add (ih (by omega))
                  apply IBox30.mem_mulFast
                  · have h1 := IBox30.mem_ofRat (if shellKernelCoeff s k n < 0 then -(shellKernelCoeff s k n) else shellKernelCoeff s k n)
                      (by decide : (0 : ℤ) < 10000000000)
                    have habs : ((if shellKernelCoeff s k n < 0 then -(shellKernelCoeff s k n) else shellKernelCoeff s k n : ℤ) : ℝ) =
                        |(shellKernelCoeff s k n : ℝ)| := by
                      split_ifs with hlt
                      · rw [Int.cast_neg, abs_of_neg (by exact_mod_cast hlt)]
                      · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ shellKernelCoeff s k n by omega))]
                    simpa [habs] using h1
                  · refine ⟨by simp; exact div_nonneg (by exact_mod_cast (hmpDiffR n (by omega)).2.2.1) iScale30_real_pos.le, le_rfl⟩
          exact haux 13 le_rfl
        have houter : ∀ n, ((List.range n).foldl (fun acc k =>
            let qErr := (List.range 13).foldl (fun qAcc q =>
              let c := shellKernelCoeff s k q
              if c == 0 then qAcc
              else
                let ca := if c < 0 then -c else c
                qAcc.add ((IBox30.ofRat ca 10000000000).mulFast (IBox30.mk 0 (mpDiffs.getD q ([], 0)).2)))
              (IBox30.ofInt 0)
            acc.add ((bm.pow k).mulFast qErr)) (IBox30.ofInt 0)).mem
            (∑ k ∈ Finset.range n, |radialU r - (trialMesh : ℝ) / 2| ^ k *
              ∑ q ∈ Finset.range 13, (|(shellKernelCoeff s k q : ℝ)| / 10000000000) *
                (((mpDiffs.getD q ([], 0)).2 : ℝ) / (iScale30 : ℝ))) := by
          intro n; induction n with
          | zero => simpa using IBox30.mem_ofInt 0
          | succ n ih =>
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
              dsimp only
              exact IBox30.mem_add ih (IBox30.mem_mulFast (IBox30.mem_pow hbm n) (hq_mem n))
        exact houter 7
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
        rw [hsub]; push_cast; rw [add_div]
        linarith [htri, hsk_raw, hacc_mem.2, h2]
      exact hle30.trans (IBox30.errToIBox_ge _)
    have htri2 := abs_add_le
      (trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
        evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
      (evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)))
    have hcancel : (trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) -
        evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ))) +
        evalPoly (pR s) (((r : ℝ) - (rc : ℝ)) / (W_r : ℝ)) =
        trialShellKernel (shellCapOfId shId) A_sh B_sh s r / (10000000000 : ℝ) := by ring
    rw [hcancel] at htri2
    push_cast; rw [add_div]; linarith

/-! ### Multi-Shell Combiners (`k01PolyBoxDataMR`, `k012PolyBoxDataMR`) -/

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

def k012PolyBoxDataMR (t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ) :
    List (List IBox × ℤ × ℤ) :=
  addKernelPolyDataMR
    (k01PolyBoxDataMR t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L)
    (shellPolyTruncBoxDataMR 2 95599 98264 t2A i2A t2B i2B a b rc W L)

lemma k012PolyBoxDataMR_len (t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ) :
    (k012PolyBoxDataMR t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L).length = 11 :=
  addKernelPolyDataMR_len (k01PolyBoxDataMR_len ..) (shellPolyTruncBoxDataMR_len ..)

private lemma polyMem_zipWith_add : ∀ {psB qsB : List IBox} {ps qs : List ℝ},
    PolyMem psB ps → PolyMem qsB qs →
    PolyMem (List.zipWith IBox.add psB qsB) (List.zipWith (· + ·) ps qs)
  | [], [], [], [], _, _ => trivial
  | aB :: psB, bB :: qsB, a :: ps, b :: qs, ha, hb =>
      ⟨IBox.mem_add ha.1 hb.1, polyMem_zipWith_add ha.2 hb.2⟩
  | [], _ :: _, [], _, _, _ => trivial
  | _ :: _, [], _, [], _, _ => trivial
  | [], [], _ :: _, _, h, _ => False.elim h
  | [], [], [], _ :: _, _, h => False.elim h
  | _ :: _, _, [], _, h, _ => False.elim h
  | _, _ :: _, _, [], _, h => False.elim h
  | [], _ :: _, _ :: _, _, h, _ => False.elim h
  | _ :: _, [], _, _ :: _, _, h => False.elim h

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
  · intro s; rw [addKernelPolyDataMR_getD hALen hBLen s]; dsimp only; simp [hAL s, hBL s]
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

end TrialJCertRadialMR2

end PrimeGap186
