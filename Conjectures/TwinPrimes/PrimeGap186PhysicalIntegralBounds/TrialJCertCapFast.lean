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

/-- Fast equivalent of `evalHankelBlockBox` that precomputes `tMat` once per frequency
(avoiding 10x redundant recomputation of `T s1 k2`) and reads from precomputed `pList`, `errList`. -/
def evalHankelBlockBoxFast (a b L : ℕ) (maskBox : IBox)
    (pList : List (List IBox)) (errList : List ℤ)
    (PsiBox : Fin 11 → Fin 11 → CBox) (EBox : List CBox) : CBox :=
  let zeroC := CBox.ofIBox (IBox.ofInt 0)
  let zeroI := IBox.ofInt 0
  let pGet : Fin 11 → List IBox := fun s => pList.getD s.1 []
  let eGet : Fin 11 → ℤ := fun s => errList.getD s.1 0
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
  let kMaxList : List ℤ := (List.finRange 11).map (fun s => ((pGet s).map IBox.absHi).sum + eGet s)
  let kMax : Fin 11 → ℤ := fun s => kMaxList.getD s.1 0
  let errSum : IBox := (List.finRange 11).foldl (fun acc₁ s₁ =>
    (List.finRange 11).foldl (fun acc₂ s₂ =>
      let psiHi := IBox.mk 0 (PsiBox s₁ s₂).normL1Hi
      let e12 := ((IBox.mk 0 (eGet s₁)).mulFast (IBox.mk 0 (kMax s₂))).add
        ((IBox.mk 0 (kMax s₁)).mulFast (IBox.mk 0 (eGet s₂)))
      acc₂.add (psiHi.mulFast e12)) acc₁) zeroI
  let radErr := (((IBox.mk 0 maskBox.absHi).mulFast errSum).mulFast (geomSumPosBox a b)).hi
  mainBox.widen radErr

lemma evalHankelBlockBoxFast_eq (a b L : ℕ) (maskBox : IBox)
    (pBox : Fin 11 → List IBox) (errK : Fin 11 → ℤ)
    (PsiBox : Fin 11 → Fin 11 → CBox) (EBox : List CBox) :
    evalHankelBlockBoxFast a b L maskBox
      ((List.finRange 11).map pBox) ((List.finRange 11).map errK) PsiBox EBox =
    evalHankelBlockBox a b L maskBox pBox errK PsiBox EBox := by
  unfold evalHankelBlockBoxFast evalHankelBlockBox
  have hp : (fun s : Fin 11 => ((List.finRange 11).map pBox).getD s.1 []) = pBox := by
    funext s; exact finRange11_map_getD pBox [] s
  have he : (fun s : Fin 11 => ((List.finRange 11).map errK).getD s.1 0) = errK := by
    funext s; exact finRange11_map_getD errK 0 s
  dsimp only
  simp only [finRange11_map_getD]
  congr 1
  · congr 1
    refine foldl_congr_mem (List.range L) _ _ (fun acc₁ k₁ _ => ?_) _
    refine foldl_congr_mem (List.range L) _ _ (fun acc₂ k₂ hk₂ => ?_) _
    have hk₂' : k₂ < L := List.mem_range.mp hk₂
    congr 2
    refine foldl_congr_mem (List.finRange 11) _ _ (fun acc s₁ _ => ?_) _
    rw [finRange11_map_getD, range_map_getD L _ _ hk₂']

/-- Fast equivalent of `evalBlockMChunk10Tight` that materializes `pBox` and `err` once per block
and uses `evalHankelBlockBoxFast`. -/
def evalBlockMChunk10Fast (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pBox : Fin 11 → List IBox) (err : Fin 11 → ℤ)
    (ms : List (ℕ × List CBox)) : IBox :=
  let sps := shiftedPowSums a b rc P
  let pList := (List.finRange 11).map pBox
  let eList := (List.finRange 11).map err
  ms.foldl (fun acc pair =>
    let m := pair.1
    let Q := pair.2
    let psiMat := evalPsiMat10Tight Q
    let EBox := evalRBlockPowListBoxTight2 a b rc W L Nt m sps
    let term := evalHankelBlockBoxFast a b L maskBox pList eList (psiMatLookup psiMat) EBox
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
  rw [evalHankelBlockBoxFast_eq]

end PrimeGap186PhysicalIntegralBounds
