import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapScale2

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

private lemma finRange11_map_getD {α : Type*} (f : Fin 11 → α) (d : α) (s : Fin 11) :
    ((List.finRange 11).map f).getD s.1 d = f s := by
  have hlen : s.1 < ((List.finRange 11).map f).length := by simp [s.2]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_finRange]
  rfl

private lemma range_map_getD {α : Type*} (L : ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : k < L) :
    ((List.range L).map f).getD k d = f k := by
  have hlen : k < ((List.range L).map f).length := by simp [hk]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_range]

private lemma foldl_congr_mem {α β : Type*} (xs : List β) (f g : α → β → α)
    (h : ∀ acc, ∀ x ∈ xs, f acc x = g acc x) (init : α) :
    xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h init x (List.mem_cons_self ..)]
    exact ih (fun acc y hy => h acc y (List.mem_cons_of_mem x hy)) _

/-- Fast equivalent of `evalRBlockPowListBoxTight2` that reuses block-invariant
`uRe`, `expRcBa`, and `scaledMoms` (avoiding 1000x redundant giant-integer divisions
and 100x redundant `IBox2.expSplit2` calls per block). -/
def evalRBlockPowListBoxFast (W L Nt m rc : ℕ) (uRe expRcBa : IBox)
    (scaledMoms : List IBox) : List CBox :=
  let zeroI := IBox.ofInt 0
  let expRc := cbExpPosConjRootTight2 m rc
  let uBox := expArgPosBox jM m W jSigmaNum jSigmaDen
  let basis := evalCBasis uBox Nt
  let uIm := IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ))
  let uHi := uRe.add uIm
  let expU := uHi.expHalve 13
  let remBox := (powDivFactBox uHi Nt).mulFast expU
  let errInt := (expRcBa.mulFast remBox).hi
  (List.range (2 * L)).map (fun d =>
    let moms := (List.range Nt).map (fun n => scaledMoms.getD (d + n) zeroI)
    evalBlockFromBasis expRc moms basis errInt)

lemma evalRBlockPowListBoxFast_eq (a b rc W L Nt m : ℕ) (sps : List ℤ) :
    evalRBlockPowListBoxFast W L Nt m rc
      (IBox.ofRat (7 * (W : ℤ)) 20000)
      ((toIBox2 (IBox2.expSplit2 (7 * (rc : ℤ)) 20000)).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ)))
      ((List.range (2 * L + Nt)).map (fun k => IBox.ofRat (sps.getD k 0) ((W : ℤ) ^ k))) =
    evalRBlockPowListBoxTight2 a b rc W L Nt m sps := by
  unfold evalRBlockPowListBoxFast evalRBlockPowListBoxTight2
  dsimp only
  refine List.map_congr_left (fun d hd => ?_)
  have hd' : d < 2 * L := List.mem_range.mp hd
  congr 1
  refine List.map_congr_left (fun n hn => ?_)
  have hn' : n < Nt := List.mem_range.mp hn
  exact range_map_getD (2 * L + Nt) _ _ (by omega)

/-- Fast equivalent of `evalHankelBlockBox` that precomputes `tMat` once per frequency
and reuses block-invariant `pList`, `e12Mat`, `maskAbs`, and `geomBox`. -/
def evalHankelBlockBoxFast (L : ℕ) (maskBox maskAbs geomBox : IBox)
    (pList : List (List IBox)) (e12Mat : List (List IBox))
    (PsiBox : Fin 11 → Fin 11 → CBox) (EBox : List CBox) : CBox :=
  let zeroC := CBox.ofIBox (IBox.ofInt 0)
  let zeroI := IBox.ofInt 0
  let pGet : Fin 11 → List IBox := fun s => pList.getD s.1 []
  let tMat : List (List CBox) := (List.finRange 11).map (fun s₁ =>
    (List.range L).map (fun k₂ =>
      (List.finRange 11).foldl (fun acc s₂ =>
        acc.add (CBox.mulIBox ((pGet s₂).getD k₂ zeroI) (PsiBox s₁ s₂))) zeroC))
  let tGet : Fin 11 → ℕ → CBox := fun s₁ k₂ => (tMat.getD s₁.1 []).getD k₂ zeroC
  let Q : ℕ → ℕ → CBox := fun k₁ k₂ =>
    (List.finRange 11).foldl (fun acc s₁ =>
      acc.add (CBox.mulIBox ((pGet s₁).getD k₁ zeroI) (tGet s₁ k₂))) zeroC
  let mainSum : CBox := (List.range L).foldl (fun acc₁ k₁ =>
    (List.range L).foldl (fun acc₂ k₂ =>
      acc₂.add ((Q k₁ k₂).mulFast (EBox.getD (k₁ + k₂) zeroC))) acc₁) zeroC
  let mainBox := CBox.mulIBox maskBox mainSum
  let errSum : IBox := (List.finRange 11).foldl (fun acc₁ s₁ =>
    (List.finRange 11).foldl (fun acc₂ s₂ =>
      let psiHi := IBox.mk 0 (PsiBox s₁ s₂).normL1Hi
      let e12 := (e12Mat.getD s₁.1 []).getD s₂.1 zeroI
      acc₂.add (psiHi.mulFast e12)) acc₁) zeroI
  let radErr := ((maskAbs.mulFast errSum).mulFast geomBox).hi
  mainBox.widen radErr

lemma evalHankelBlockBoxFast_eq (a b L : ℕ) (maskBox : IBox)
    (pBox : Fin 11 → List IBox) (errK : Fin 11 → ℤ)
    (PsiBox : Fin 11 → Fin 11 → CBox) (EBox : List CBox) :
    let pList := (List.finRange 11).map pBox
    let eList := (List.finRange 11).map errK
    let kMaxList := (List.finRange 11).map (fun s => ((pList.getD s.1 []).map IBox.absHi).sum + eList.getD s.1 0)
    let e12Mat := (List.finRange 11).map (fun s₁ =>
      (List.finRange 11).map (fun s₂ =>
        ((IBox.mk 0 (eList.getD s₁.1 0)).mulFast (IBox.mk 0 (kMaxList.getD s₂.1 0))).add
          ((IBox.mk 0 (kMaxList.getD s₁.1 0)).mulFast (IBox.mk 0 (eList.getD s₂.1 0)))))
    evalHankelBlockBoxFast L maskBox (IBox.mk 0 maskBox.absHi) (geomSumPosBox a b)
      pList e12Mat PsiBox EBox =
    evalHankelBlockBox a b L maskBox pBox errK PsiBox EBox := by
  unfold evalHankelBlockBoxFast evalHankelBlockBox
  dsimp only
  simp only [finRange11_map_getD]
  refine congrArg (fun (m : CBox) => CBox.widen (CBox.mulIBox maskBox m) _) ?_
  refine foldl_congr_mem (List.range L) _ _ (fun acc₁ k₁ _ => ?_) _
  refine foldl_congr_mem (List.range L) _ _ (fun acc₂ k₂ hk₂ => ?_) _
  have hk₂' : k₂ < L := List.mem_range.mp hk₂
  refine congrArg (fun (q : CBox) => acc₂.add (q.mulFast (EBox.getD (k₁ + k₂) (CBox.ofIBox (IBox.ofInt 0))))) ?_
  refine foldl_congr_mem (List.finRange 11) _ _ (fun acc s₁ _ => ?_) _
  rw [range_map_getD L _ _ hk₂']

/-- Fast equivalent of `evalBlockMChunk10Tight` that hoists all block-invariant
precomputations (`scaledMoms`, `uRe`, `expRcBa`, `pList`, `e12Mat`, `geomBox`)
out of the frequency loop. -/
def evalBlockMChunk10Fast (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pBox : Fin 11 → List IBox) (err : Fin 11 → ℤ)
    (ms : List (ℕ × List CBox)) : IBox :=
  let sps := shiftedPowSums a b rc P
  let uRe := IBox.ofRat (7 * (W : ℤ)) 20000
  let expRcBa := (toIBox2 (IBox2.expSplit2 (7 * (rc : ℤ)) 20000)).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ))
  let scaledMoms := (List.range (2 * L + Nt)).map (fun k => IBox.ofRat (sps.getD k 0) ((W : ℤ) ^ k))
  let pList := (List.finRange 11).map pBox
  let eList := (List.finRange 11).map err
  let kMaxList := (List.finRange 11).map (fun s => ((pList.getD s.1 []).map IBox.absHi).sum + eList.getD s.1 0)
  let e12Mat := (List.finRange 11).map (fun s₁ =>
    (List.finRange 11).map (fun s₂ =>
      ((IBox.mk 0 (eList.getD s₁.1 0)).mulFast (IBox.mk 0 (kMaxList.getD s₂.1 0))).add
        ((IBox.mk 0 (kMaxList.getD s₁.1 0)).mulFast (IBox.mk 0 (eList.getD s₂.1 0)))))
  let maskAbs := IBox.mk 0 maskBox.absHi
  let geomBox := geomSumPosBox a b
  ms.foldl (fun acc pair =>
    let m := pair.1
    let Q := pair.2
    let psiMat := evalPsiMat10Tight Q
    let EBox := evalRBlockPowListBoxFast W L Nt m rc uRe expRcBa scaledMoms
    let term := evalHankelBlockBoxFast L maskBox maskAbs geomBox pList e12Mat (psiMatLookup psiMat) EBox
    let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
    acc.add (coeff.mulFast term.re)) (IBox.ofInt 0)

lemma evalBlockMChunk10Fast_eq (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pBox : Fin 11 → List IBox) (err : Fin 11 → ℤ)
    (ms : List (ℕ × List CBox)) :
    evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err ms =
    evalBlockMChunk10Tight a b rc W L Nt P maskBox pBox err ms := by
  unfold evalBlockMChunk10Fast evalBlockMChunk10Tight
  dsimp only
  refine foldl_congr_mem ms _ _ (fun acc pair _ => ?_) _
  rw [evalRBlockPowListBoxFast_eq, evalHankelBlockBoxFast_eq]

end PrimeGap186PhysicalIntegralBounds
