import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2Kind12

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set PrimeGap186PhysicalIntegralBounds

namespace PrimeGap186

section WeightedTVPerturbation

/-- Weighted total-variation perturbation bound: if `|g n - h n| ≤ δ n` for all `n < D`,
then `TV_D(g) ≤ TV_D(h) + 2 * ∑ n ∈ Finset.range D, δ n`. Because `prof(t)^2` decays rapidly,
this is roughly 175x tighter than the uniform `2 * D * ε` bound. -/
lemma tv_weighted_perturbation_le {D : ℕ} (hD : 1 ≤ D) (g h δ : ℕ → ℝ)
    (hδ_nn : ∀ n < D, 0 ≤ δ n)
    (hdiff : ∀ n < D, |g n - h n| ≤ δ n) :
    |g 0| + (∑ n ∈ Finset.range (D - 1), |g n - g (n + 1)|) + |g (D - 1)| ≤
      (|h 0| + (∑ n ∈ Finset.range (D - 1), |h n - h (n + 1)|) + |h (D - 1)|) +
        2 * ∑ n ∈ Finset.range D, δ n := by
  have h0 : |g 0| ≤ |h 0| + δ 0 := by
    have hsplit : g 0 = h 0 + (g 0 - h 0) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add_left (hdiff 0 (by omega)) _)
  have hlast : |g (D - 1)| ≤ |h (D - 1)| + δ (D - 1) := by
    have hsplit : g (D - 1) = h (D - 1) + (g (D - 1) - h (D - 1)) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add_left (hdiff (D - 1) (by omega)) _)
  have hstep : ∀ n ∈ Finset.range (D - 1),
      |g n - g (n + 1)| ≤ |h n - h (n + 1)| + δ n + δ (n + 1) := by
    intro n hn
    have hlt : n < D - 1 := Finset.mem_range.mp hn
    have hsplit : g n - g (n + 1) = (h n - h (n + 1)) + ((g n - h n) - (g (n + 1) - h (n + 1))) := by ring
    rw [hsplit]
    have h1 := abs_add_le (h n - h (n + 1)) ((g n - h n) - (g (n + 1) - h (n + 1)))
    have h2 := abs_sub (g n - h n) (g (n + 1) - h (n + 1))
    linarith [hdiff n (by omega), hdiff (n + 1) (by omega)]
  have hsum : ∑ n ∈ Finset.range (D - 1), |g n - g (n + 1)| ≤
      (∑ n ∈ Finset.range (D - 1), |h n - h (n + 1)|) +
      (∑ n ∈ Finset.range (D - 1), δ n) +
      (∑ n ∈ Finset.range (D - 1), δ (n + 1)) := by
    calc ∑ n ∈ Finset.range (D - 1), |g n - g (n + 1)|
        ≤ ∑ n ∈ Finset.range (D - 1), (|h n - h (n + 1)| + δ n + δ (n + 1)) :=
          Finset.sum_le_sum hstep
      _ = (∑ n ∈ Finset.range (D - 1), |h n - h (n + 1)|) +
          (∑ n ∈ Finset.range (D - 1), δ n) +
          (∑ n ∈ Finset.range (D - 1), δ (n + 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum_range1 : (∑ n ∈ Finset.range (D - 1), δ n) + δ (D - 1) =
      ∑ n ∈ Finset.range D, δ n := by
    have hDeq : D = (D - 1) + 1 := by omega
    conv_rhs => rw [hDeq, Finset.sum_range_succ]
  have hsum_range2 : δ 0 + (∑ n ∈ Finset.range (D - 1), δ (n + 1)) =
      ∑ n ∈ Finset.range D, δ n := by
    have hDeq : D = (D - 1) + 1 := by omega
    conv_rhs => rw [hDeq, Finset.sum_range_succ']
    ring
  linarith

end WeightedTVPerturbation

section Jet11Soundness

/-- Exact `CJet11` evaluation of `evalJet11Block2`: the `ε1 * ε2` coefficient of
`(jets[0])^(d - B.length) * ∏_{e ∈ B} jets[e]`. -/
def evalCJet11Block (d : ℕ) (jets : ℕ → CJet11) (B : List ℕ) : ℂ :=
  let base := (jets 0).pow (d - B.length)
  let prod := B.foldl (fun acc e => acc.mul (jets e)) base
  prod.c12

private lemma foldl_jet11_mem (jetsB : List Jet11Box2) (jets : ℕ → CJet11)
    (hjets : ∀ e, (jetsB.getD e Jet11Box2.zero).mem (jets e)) :
    ∀ (B : List ℕ) (accB : Jet11Box2) (accV : CJet11),
      accB.mem accV →
      (B.foldl (fun acc e => acc.mul (jetsB.getD e Jet11Box2.zero)) accB).mem
        (B.foldl (fun acc e => acc.mul (jets e)) accV)
  | [], _, _, hacc => hacc
  | e :: rest, accB, accV, hacc =>
      foldl_jet11_mem jetsB jets hjets rest _ _ (Jet11Box2.mem_mul hacc (hjets e))

lemma mem_evalJet11Block2 (d : ℕ) (jetsB : List Jet11Box2) (jets : ℕ → CJet11)
    (hjets : ∀ e, (jetsB.getD e Jet11Box2.zero).mem (jets e)) (B : List ℕ) :
    (evalJet11Block2 d jetsB B).mem (evalCJet11Block d jets B) := by
  unfold evalJet11Block2 evalCJet11Block
  dsimp only
  have hbase : ((jetsB.getD 0 Jet11Box2.zero).pow (d - B.length)).mem
      ((jets 0).pow (d - B.length)) :=
    Jet11Box2.mem_pow (hjets 0) (d - B.length)
  exact (foldl_jet11_mem jetsB jets hjets B _ _ hbase).2.2.2

private lemma foldl_jet11_entry_mem (jetsB : List Jet11Box2) (jets : ℕ → CJet11)
    (hjets : ∀ e, (jetsB.getD e Jet11Box2.zero).mem (jets e)) :
    ∀ (L : List (ℕ × List ℕ)) (accB : CBox2) (accV : ℂ),
      accB.mem accV →
      (L.foldl (fun acc p => acc.add ((evalJet11Block2 39 jetsB p.2).scaleInt (p.1 : ℤ))) accB).mem
        (accV + (L.map (fun p => (p.1 : ℂ) * evalCJet11Block 39 jets p.2)).sum)
  | [], accB, accV, hacc => by simpa using hacc
  | p :: rest, accB, accV, hacc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hterm : ((evalJet11Block2 39 jetsB p.2).scaleInt (p.1 : ℤ)).mem
          ((p.1 : ℂ) * evalCJet11Block 39 jets p.2) := by
        simpa using CBox2.mem_scaleInt (p.1 : ℤ) (mem_evalJet11Block2 39 jetsB jets hjets p.2)
      have hstep := foldl_jet11_entry_mem jetsB jets hjets rest _ _ (CBox2.mem_add hacc hterm)
      have heq : accV + (p.1 : ℂ) * evalCJet11Block 39 jets p.2 +
          (rest.map (fun q => (q.1 : ℂ) * evalCJet11Block 39 jets q.2)).sum =
          accV + ((p.1 : ℂ) * evalCJet11Block 39 jets p.2 +
          (rest.map (fun q => (q.1 : ℂ) * evalCJet11Block 39 jets q.2)).sum) := by ring
      rwa [heq] at hstep

/-- Soundness of `evalInner2Kind1BinGMat2`: entry `(s₁, s₂)` encloses the exact `CJet11`
expansion for `(s₁, s₂)`. -/
theorem mem_evalInner2Kind1BinGMat2 (jetsB : List Jet11Box2) (jets : ℕ → CJet11)
    (hjets : ∀ e, (jetsB.getD e Jet11Box2.zero).mem (jets e)) (s₁ s₂ : Fin 11) :
    (cmatGet2 (evalInner2Kind1BinGMat2 jetsB) s₁ s₂).mem
      ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map
        (fun p => (p.1 : ℂ) * evalCJet11Block 39 jets p.2)).sum := by
  have hget : cmatGet2 (evalInner2Kind1BinGMat2 jetsB) s₁ s₂ =
      evalInner2Kind1BinGEntry2 jetsB s₁ s₂ := by
    unfold cmatGet2 evalInner2Kind1BinGMat2
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [hget]
  unfold evalInner2Kind1BinGEntry2
  have h0 : (CBox2.ofIBox (IBox2.ofInt 0)).mem (0 : ℂ) :=
    CBox2.mem_ofIBox (IBox2.mem_ofInt 0)
  have hmain := foldl_jet11_entry_mem jetsB jets hjets
    (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)) _ _ h0
  rw [expandSignature_eq_map_nat]
  simpa [List.map_map] using hmain

private lemma foldl_combineCMat2_mem (s₁ s₂ : Fin 11) :
    ∀ (terms : List (IBox2 × List (List CBox2))) (vals : List (ℝ × (Fin 11 → Fin 11 → ℂ)))
      (accB : CBox2) (accV : ℂ),
      terms.length = vals.length →
      (∀ i (hi : i < terms.length),
        (terms[i]'hi).1.mem (vals[i]'(by omega)).1 ∧
        (cmatGet2 (terms[i]'hi).2 s₁ s₂).mem ((vals[i]'(by omega)).2 s₁ s₂)) →
      accB.mem accV →
      (terms.foldl (fun acc t => acc.add ((CBox2.ofIBox t.1).mulFast (cmatGet2 t.2 s₁ s₂))) accB).mem
        (accV + (vals.map (fun v => ((v.1 : ℝ) : ℂ) * v.2 s₁ s₂)).sum)
  | [], [], accB, accV, _, _, hacc => by simpa using hacc
  | t :: ts, v :: vs, accB, accV, hlen, hmem, hacc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hhead := hmem 0 (by simp)
      have hterm : ((CBox2.ofIBox t.1).mulFast (cmatGet2 t.2 s₁ s₂)).mem
          (((v.1 : ℝ) : ℂ) * v.2 s₁ s₂) :=
        CBox2.mem_mulFast (CBox2.mem_ofIBox hhead.1) hhead.2
      have htail : ∀ i (hi : i < ts.length),
          (ts[i]'hi).1.mem (vs[i]'(by simp at hlen; omega)).1 ∧
          (cmatGet2 (ts[i]'hi).2 s₁ s₂).mem ((vs[i]'(by simp at hlen; omega)).2 s₁ s₂) := by
        intro i hi
        simpa using hmem (i + 1) (by simp; omega)
      have hstep := foldl_combineCMat2_mem s₁ s₂ ts vs _ _ (by simp at hlen; exact hlen)
        htail (CBox2.mem_add hacc hterm)
      have heq : accV + ((v.1 : ℝ) : ℂ) * v.2 s₁ s₂ +
          (vs.map (fun w => ((w.1 : ℝ) : ℂ) * w.2 s₁ s₂)).sum =
          accV + (((v.1 : ℝ) : ℂ) * v.2 s₁ s₂ +
          (vs.map (fun w => ((w.1 : ℝ) : ℂ) * w.2 s₁ s₂)).sum) := by ring
      rwa [heq] at hstep

/-- Soundness of `combineCMat2`: linearly combining `B_q` bin `CBox2` matrices encloses the
corresponding weighted sum of complex matrices. -/
theorem mem_combineCMat2 (terms : List (IBox2 × List (List CBox2)))
    (vals : List (ℝ × (Fin 11 → Fin 11 → ℂ))) (hlen : terms.length = vals.length)
    (s₁ s₂ : Fin 11)
    (hmem : ∀ i (hi : i < terms.length),
      (terms[i]'hi).1.mem (vals[i]'(by omega)).1 ∧
      (cmatGet2 (terms[i]'hi).2 s₁ s₂).mem ((vals[i]'(by omega)).2 s₁ s₂)) :
    (cmatGet2 (combineCMat2 terms) s₁ s₂).mem
      (vals.map (fun v => ((v.1 : ℝ) : ℂ) * v.2 s₁ s₂)).sum := by
  have hget : cmatGet2 (combineCMat2 terms) s₁ s₂ =
      terms.foldl (fun acc t => acc.add ((CBox2.ofIBox t.1).mulFast (cmatGet2 t.2 s₁ s₂)))
        (CBox2.ofIBox (IBox2.ofInt 0)) := by
    unfold cmatGet2 combineCMat2
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [hget]
  have h0 : (CBox2.ofIBox (IBox2.ofInt 0)).mem (0 : ℂ) :=
    CBox2.mem_ofIBox (IBox2.mem_ofInt 0)
  simpa using foldl_combineCMat2_mem s₁ s₂ terms vals _ _ hlen hmem h0

end Jet11Soundness

section Jet3Soundness

/-- Exact `CJet3` evaluation of `evalJet3Block2`: the `ε^3` coefficient of
`(jets[0])^(d - B.length) * ∏_{e ∈ B} jets[e]`. -/
def evalCJet3Block (d : ℕ) (jets : ℕ → CJet3) (B : List ℕ) : ℂ :=
  let base := (jets 0).pow (d - B.length)
  let prod := B.foldl (fun acc e => acc.mul (jets e)) base
  prod.c3

private lemma foldl_jet3_mem (jetsB : List Jet3Box2) (jets : ℕ → CJet3)
    (hjets : ∀ e, (jetsB.getD e Jet3Box2.zero).mem (jets e)) :
    ∀ (B : List ℕ) (accB : Jet3Box2) (accV : CJet3),
      accB.mem accV →
      (B.foldl (fun acc e => acc.mul (jetsB.getD e Jet3Box2.zero)) accB).mem
        (B.foldl (fun acc e => acc.mul (jets e)) accV)
  | [], _, _, hacc => hacc
  | e :: rest, accB, accV, hacc =>
      foldl_jet3_mem jetsB jets hjets rest _ _ (Jet3Box2.mem_mul hacc (hjets e))

lemma mem_evalJet3Block2 (d : ℕ) (jetsB : List Jet3Box2) (jets : ℕ → CJet3)
    (hjets : ∀ e, (jetsB.getD e Jet3Box2.zero).mem (jets e)) (B : List ℕ) :
    (evalJet3Block2 d jetsB B).mem (evalCJet3Block d jets B) := by
  unfold evalJet3Block2 evalCJet3Block
  dsimp only
  have hbase : ((jetsB.getD 0 Jet3Box2.zero).pow (d - B.length)).mem
      ((jets 0).pow (d - B.length)) :=
    Jet3Box2.mem_pow (hjets 0) (d - B.length)
  exact (foldl_jet3_mem jetsB jets hjets B _ _ hbase).2.2.2

private lemma foldl_jet3_entry_mem (jetsB : List Jet3Box2) (jets : ℕ → CJet3)
    (hjets : ∀ e, (jetsB.getD e Jet3Box2.zero).mem (jets e)) :
    ∀ (L : List (ℕ × List ℕ)) (accB : CBox2) (accV : ℂ),
      accB.mem accV →
      (L.foldl (fun acc p => acc.add ((evalJet3Block2 39 jetsB p.2).scaleInt (p.1 : ℤ))) accB).mem
        (accV + (L.map (fun p => (p.1 : ℂ) * evalCJet3Block 39 jets p.2)).sum)
  | [], accB, accV, hacc => by simpa using hacc
  | p :: rest, accB, accV, hacc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hterm : ((evalJet3Block2 39 jetsB p.2).scaleInt (p.1 : ℤ)).mem
          ((p.1 : ℂ) * evalCJet3Block 39 jets p.2) := by
        simpa using CBox2.mem_scaleInt (p.1 : ℤ) (mem_evalJet3Block2 39 jetsB jets hjets p.2)
      have hstep := foldl_jet3_entry_mem jetsB jets hjets rest _ _ (CBox2.mem_add hacc hterm)
      have heq : accV + (p.1 : ℂ) * evalCJet3Block 39 jets p.2 +
          (rest.map (fun q => (q.1 : ℂ) * evalCJet3Block 39 jets q.2)).sum =
          accV + ((p.1 : ℂ) * evalCJet3Block 39 jets p.2 +
          (rest.map (fun q => (q.1 : ℂ) * evalCJet3Block 39 jets q.2)).sum) := by ring
      rwa [heq] at hstep

/-- Soundness of `evalInner2Kind2GMat2`: entry `(s₁, s₂)` encloses the exact `CJet3`
expansion for `(s₁, s₂)`. -/
theorem mem_evalInner2Kind2GMat2 (jetsB : List Jet3Box2) (jets : ℕ → CJet3)
    (hjets : ∀ e, (jetsB.getD e Jet3Box2.zero).mem (jets e)) (s₁ s₂ : Fin 11) :
    (cmatGet2 (evalInner2Kind2GMat2 jetsB) s₁ s₂).mem
      ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map
        (fun p => (p.1 : ℂ) * evalCJet3Block 39 jets p.2)).sum := by
  have hget : cmatGet2 (evalInner2Kind2GMat2 jetsB) s₁ s₂ =
      evalInner2Kind2GEntry2 jetsB s₁ s₂ := by
    unfold cmatGet2 evalInner2Kind2GMat2
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [hget]
  unfold evalInner2Kind2GEntry2
  have h0 : (CBox2.ofIBox (IBox2.ofInt 0)).mem (0 : ℂ) :=
    CBox2.mem_ofIBox (IBox2.mem_ofInt 0)
  have hmain := foldl_jet3_entry_mem jetsB jets hjets
    (expandSignatureNat 39 (trialAngularList s₁ ++ trialAngularList s₂)) _ _ h0
  rw [expandSignature_eq_map_nat]
  simpa [List.map_map] using hmain

end Jet3Soundness

end PrimeGap186
