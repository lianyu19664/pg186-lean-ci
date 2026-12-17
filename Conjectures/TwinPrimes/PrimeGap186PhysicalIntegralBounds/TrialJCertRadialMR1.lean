import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertRadialMRBase

set_option Elab.async false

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

private lemma faulhaberTable30MR_getD (W k : ℕ) (hk : k < 26) :
    (faulhaberTable30MR W).getD k [] = faulhaberScaled30 k W := by
  unfold faulhaberTable30MR
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
  exact faulhaberScaled30MR_eq hk

private lemma prefixIntegratePoly30MR_eq (mp0 : IBox30) (W : ℕ) (cs : List IBox30)
    (hlen : cs.length ≤ 26) :
    prefixIntegratePoly30MR mp0 W (faulhaberTable30MR W) cs = prefixIntegratePoly30 mp0 W cs := by
  unfold prefixIntegratePoly30MR prefixIntegratePoly30
  dsimp only
  refine foldl_congr_mem_mr (List.range cs.length) _ _ (fun acc k hk => ?_) _
  have hk' : k < 26 := by have := List.mem_range.mp hk; omega
  rw [faulhaberTable30MR_getD W k hk']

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
  rw [Nat.max_eq_right (by omega : 1 ≤ cs.length + 1)] at h
  exact h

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

private lemma margLtCRadialMRList_getD (mpRow : List IBox30) (N₀ N₁ X rc W_r L q : ℕ) (hq : q < 13) :
    (margLtCRadialMRList mpRow N₀ N₁ X rc W_r L).getD q ([], 0) =
      let c0 := ibox30ToMR (IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (N₀ : ℤ)) ((N₁ - N₀ : ℕ) : ℤ))
      let c1 := ibox30ToMR (IBox30.ofRat (-(W_r : ℤ)) ((N₁ - N₀ : ℕ) : ℤ))
      let pref := prefixIntegratePoly30 (mpRow.getD q (IBox30.ofInt 0)) (N₁ - N₀)
        (margLtCBlockPoly30 N₀ (N₁ - N₀) q).1
      let comp := applyAffineMatMR (mkAffineMatMR c0 c1 26 L) L (pref.map ibox30ToMR)
      (comp.1, (margLtCBlockPoly30 N₀ (N₁ - N₀) q).2 + comp.2) := by
  unfold margLtCRadialMRList margLtCBlockPoly30
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hq),
      List.getElem_map, List.getElem_range]
  rw [midPowTable30MR_getD _ _ q hq, ibox30PowTable13MR_getD _ q hq]
  rw [prefixIntegratePoly30MR_eq _ _ _ (by simp [List.length_take])]

private lemma margMidRadialMRList_getD (mpRow : List IBox30) (C_sh N₀ N₁ X rc W_r L q : ℕ)
    (logA : IBox30) (hq : q < 13) :
    (margMidRadialMRList mpRow C_sh N₀ N₁ X rc W_r L logA).getD q ([], 0) =
      let c0 := ibox30ToMR (IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (N₀ : ℤ)) ((N₁ - N₀ : ℕ) : ℤ))
      let c1 := ibox30ToMR (IBox30.ofRat (-(W_r : ℤ)) ((N₁ - N₀ : ℕ) : ℤ))
      let pref := prefixIntegratePoly30 (mpRow.getD q (IBox30.ofInt 0)) (N₁ - N₀)
        (margMidBlockPoly30 C_sh N₀ (N₁ - N₀) logA q).1
      let comp := applyAffineMatMR (mkAffineMatMR c0 c1 26 L) L (pref.map ibox30ToMR)
      (comp.1, (margMidBlockPoly30 C_sh N₀ (N₁ - N₀) logA q).2 + comp.2) := by
  unfold margMidRadialMRList margMidBlockPoly30
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hq),
      List.getElem_map, List.getElem_range]
  rw [midPowTable30MR_getD _ _ q hq]
  rw [prefixIntegratePoly30MR_eq _ _ _ (by unfold p30ProdTrunc; simp [List.length_take])]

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

lemma evalPoly_replicate_zero (k : ℕ) (x : ℝ) :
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
      rw [margLtCRadialMRList_getD _ _ _ _ _ _ _ _ hq]
      dsimp only
      have hpref_len : (prefixIntegratePoly30 ((mpCommonEnds30.getD idx []).getD q (IBox30.ofInt 0)) (blk.2 - blk.1)
          (margLtCBlockPoly30 blk.1 (blk.2 - blk.1) q).1).length ≤ 27 :=
        (prefixIntegratePoly30_len_le ..).trans (by omega)
      have hcomp := applyAffineMatMR_mem (D := 26) hc0 hc1 (ListMR30.of_polyMem30 hpInt)
        (by rw [List.length_map]; exact hpref_len) hL27
      rcases hcomp with ⟨hcomp_len, hcomp_nn, pOutR, hpOutMR, hpOutApp⟩
      refine ⟨hcomp_len, add_nonneg herr_nn hcomp_nn, pOutR, hpOutMR, fun r hr => ?_⟩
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
                mul_le_mul_of_nonneg_right hle (div_nonneg he_nn (mul_nonneg hWbr.le iScale30_real_pos.le))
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
      rw [hsub, Int.cast_add, add_div]
      exact htri.trans (add_le_add h1 h2)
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
            exact margLtCRadialMRList_getD _ _ _ _ _ _ _ _ hq
          · simp only [hleC, ↓reduceIte, blkPoly]
            exact margMidRadialMRList_getD _ _ _ _ _ _ _ _ _ _ hq
        rw [hget]
        clear hget
        dsimp only
        have hpref_len : (prefixIntegratePoly30 (((shellTailEnds30 shId).getD idx []).getD q (IBox30.ofInt 0))
            (blk.2.1 - blk.1) blkPoly.1).length ≤ 27 :=
          (prefixIntegratePoly30_len_le ..).trans (by omega)
        have hcomp := applyAffineMatMR_mem (D := 26) hc0 hc1 (ListMR30.of_polyMem30 hpInt)
          (by rw [List.length_map]; exact hpref_len) hL27
        rcases hcomp with ⟨hcomp_len, hcomp_nn, pOutR, hpOutMR, hpOutApp⟩
        refine ⟨hcomp_len, add_nonneg herr_nn hcomp_nn, pOutR, hpOutMR, fun r hr => ?_⟩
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
                  mul_le_mul_of_nonneg_right hle (div_nonneg he_nn (mul_nonneg hWbr.le iScale30_real_pos.le))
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
        rw [hsub, Int.cast_add, add_div]
        exact htri.trans (add_le_add h1 h2)
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have h3 := mem_mpRadialEval30 (rc := rc) hW_r hq (by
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

end TrialJCertRadialMR2

end PrimeGap186
