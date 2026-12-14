import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHEngine

open scoped BigOperators
open MeasureTheory

namespace PrimeGap186

section TrialJReduction

/-- Canonical index in `Fin 11` for any list produced by `fiberSplit (trialAngularList s)`. -/
def sigIndex : List ℕ → Fin 11
  | [] => 0
  | [2] => 1
  | [3] => 2
  | [4] => 3
  | [5] => 4
  | [6] => 5
  | [2, 2] => 6
  | [2, 3] => 7
  | [2, 4] => 8
  | [3, 3] => 9
  | [2, 2, 2] => 10
  | _ => 0

lemma fiberSplit_mem_sig (s : Fin 11) :
    ∀ p ∈ fiberSplit (trialAngularList s),
      (p.2 : Multiset ℕ) = trialAngularSignature (sigIndex p.2) := by
  fin_cases s <;>
    simp [fiberSplit, trialAngularList, trialAngularSignature, sigIndex] <;>
    first | rfl | exact ⟨rfl, rfl⟩

/-- Scaled integer radial polynomial `10^10 * trialRadialVal s r`. -/
noncomputable def trialRadialIntVal (s : Fin 11) (r : ℕ) : ℝ :=
  ∑ d : Fin 7, (trialCoefficientInteger s d : ℝ) * radialU r ^ d.val

lemma trialRadialVal_eq_intVal_div (s : Fin 11) (r : ℕ) :
    trialRadialVal s r = trialRadialIntVal s r / 10000000000 := by
  rw [trialRadialVal_eq_sum]
  unfold trialRadialIntVal
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  ring

/-- Marginal cell weight `trialMesh * rhoBar C j * trialProfileValue j` (first power of profile). -/
noncomputable def margWeight (C j : ℕ) : ℝ :=
  (trialMesh : ℝ) * rhoBar C j * (trialProfileValue j : ℝ)

lemma margWeight_eq_cellWeight_mul (C j : ℕ) :
    margWeight C j = trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) j * (trialProfileValue j : ℝ) := by
  unfold margWeight
  rw [trialCellWeight_eq_mesh_mul_rhoBar]

lemma margWeight_nonneg (C j : ℕ) : 0 ≤ margWeight C j := by
  unfold margWeight
  have h1 : 0 ≤ (trialMesh : ℝ) := trialMesh_pos.le
  have h2 : 0 ≤ rhoBar C j := rhoBar_nonneg C j
  have h3 : 0 ≤ (trialProfileValue j : ℝ) := by
    have hmid : 0 ≤ (trialCellMidpoint j : ℝ) := by
      unfold trialCellMidpoint; push_cast; positivity
    have hprof : (trialProfileValue j : ℝ) = trialProfile (trialCellMidpoint j : ℝ) := by
      unfold trialProfileValue trialProfile
      push_cast; rfl
    rw [hprof]
    exact trialProfile_nonneg hmid
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- Single-shell marginal kernel (scaled by `10^10`) for angular signature `s : Fin 11`
and 39-coordinate sum `r`. -/
noncomputable def trialShellKernel (C_sh A_sh B_sh : ℕ) (s : Fin 11) (r : ℕ) : ℝ :=
  ∑ jX ∈ Finset.range (98264 - r),
    if A_sh ≤ r + jX ∧ r + jX < B_sh then
      margWeight C_sh jX *
        ∑ s' : Fin 11,
          trialRadialIntVal s' (r + jX) *
            ((fiberSplit (trialAngularList s')).map (fun p =>
              if sigIndex p.2 = s then (trialCellMidpoint jX : ℝ) ^ p.1 else 0)).sum
    else 0

/-- Shell-0 marginal kernel (`C = 68225`, `r + jX < 89197`). -/
noncomputable def trialKernel0 (s : Fin 11) (r : ℕ) : ℝ :=
  trialShellKernel 68225 0 89197 s r

/-- Combined Shell-0 + Shell-1 marginal kernel. -/
noncomputable def trialKernel01 (s : Fin 11) (r : ℕ) : ℝ :=
  trialKernel0 s r + trialShellKernel 49152 89197 95599 s r

/-- Combined Shell-0 + Shell-1 + Shell-2 marginal kernel. -/
noncomputable def trialKernel012 (s : Fin 11) (r : ℕ) : ℝ :=
  trialKernel01 s r + trialShellKernel 46580 95599 98264 s r

private lemma list_fiberSplit_group (s' : Fin 11) (jX : ℕ) (y : Fin 39 → ℕ) :
    ((fiberSplit (trialAngularList s')).map (fun p =>
      (trialCellMidpoint jX : ℝ) ^ p.1 * trialAngularCell (p.2 : Multiset ℕ) y)).sum =
    ∑ s : Fin 11,
      ((fiberSplit (trialAngularList s')).map (fun p =>
        if sigIndex p.2 = s then (trialCellMidpoint jX : ℝ) ^ p.1 else 0)).sum *
      trialAngularCell (trialAngularSignature s) y := by
  have hmem := fiberSplit_mem_sig s'
  have haux : ∀ (L : List (ℕ × List ℕ)),
      (∀ p ∈ L, (p.2 : Multiset ℕ) = trialAngularSignature (sigIndex p.2)) →
      (L.map (fun p => (trialCellMidpoint jX : ℝ) ^ p.1 * trialAngularCell (p.2 : Multiset ℕ) y)).sum =
      ∑ s : Fin 11,
        (L.map (fun p => if sigIndex p.2 = s then (trialCellMidpoint jX : ℝ) ^ p.1 else 0)).sum *
        trialAngularCell (trialAngularSignature s) y := by
    intro L
    induction L with
    | nil =>
        intro _
        simp only [List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
    | cons p ps ih =>
        intro hp
        have hp0 := hp p (by simp)
        have hps : ∀ q ∈ ps, (q.2 : Multiset ℕ) = trialAngularSignature (sigIndex q.2) :=
          fun q hq => hp q (by simp [hq])
        simp only [List.map_cons, List.sum_cons, ih hps]
        have hadd : ∀ s : Fin 11,
            ((if sigIndex p.2 = s then (trialCellMidpoint jX : ℝ) ^ p.1 else 0) +
              (ps.map (fun q => if sigIndex q.2 = s then (trialCellMidpoint jX : ℝ) ^ q.1 else 0)).sum) *
              trialAngularCell (trialAngularSignature s) y =
            (if sigIndex p.2 = s then
              (trialCellMidpoint jX : ℝ) ^ p.1 * trialAngularCell (trialAngularSignature s) y
            else 0) +
            (ps.map (fun q => if sigIndex q.2 = s then (trialCellMidpoint jX : ℝ) ^ q.1 else 0)).sum *
              trialAngularCell (trialAngularSignature s) y := by
          intro s; split_ifs <;> ring
        simp_rw [hadd, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single (sigIndex p.2)]
        · simp only [↓reduceIte, hp0]
        · intro s _ hne
          have hne' : sigIndex p.2 ≠ s := Ne.symm hne
          simp only [hne', ↓reduceIte]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  exact haux _ hmem

/-- Exact fiber-split reduction of `trialShellMarginal` into `trialShellKernel`. -/
lemma trialShellMarginal_eq_kernel (C_sh A_sh B_sh : ℕ)
    (inShell : ℕ → Prop) [DecidablePred inShell]
    (hiff : ∀ u, inShell u ↔ A_sh ≤ u ∧ u < B_sh) (y : Fin 39 → ℕ) :
    trialShellMarginal ((C_sh : ℝ) * (trialMesh : ℝ)) inShell y =
      (∏ k : Fin 39, (trialProfileValue (y k) : ℝ)) * (1 / (10000000000 : ℝ)) *
        ∑ s : Fin 11,
          trialShellKernel C_sh A_sh B_sh s (∑ k : Fin 39, y k) *
            trialAngularCell (trialAngularSignature s) y := by
  unfold trialShellMarginal trialShellKernel
  dsimp only
  set rY : ℕ := ∑ k : Fin 39, y k
  set P_y : ℝ := ∏ k : Fin 39, (trialProfileValue (y k) : ℝ)
  rw [mul_assoc]
  refine congrArg (P_y * ·) ?_
  have hterm : ∀ jX ∈ Finset.range (98264 - rY),
      (if inShell (rY + jX) then
        trialCellWeight ((C_sh : ℝ) * (trialMesh : ℝ)) jX * (trialProfileValue jX : ℝ) *
          ∑ s' : Fin 11, trialRadialVal s' (rY + jX) *
            ((fiberSplit (trialAngularList s')).map (fun p =>
              (trialCellMidpoint jX : ℝ) ^ p.1 * trialAngularCell (p.2 : Multiset ℕ) y)).sum
      else 0) =
      ∑ s : Fin 11,
        (1 / (10000000000 : ℝ)) *
          ((if A_sh ≤ rY + jX ∧ rY + jX < B_sh then
            margWeight C_sh jX *
              ∑ s' : Fin 11, trialRadialIntVal s' (rY + jX) *
                ((fiberSplit (trialAngularList s')).map (fun p =>
                  if sigIndex p.2 = s then (trialCellMidpoint jX : ℝ) ^ p.1 else 0)).sum
          else 0) * trialAngularCell (trialAngularSignature s) y) := by
    intro jX _
    have hcond : inShell (rY + jX) ↔ A_sh ≤ rY + jX ∧ rY + jX < B_sh := hiff (rY + jX)
    by_cases h : A_sh ≤ rY + jX ∧ rY + jX < B_sh
    · have h' : inShell (rY + jX) := hcond.mpr h
      simp_rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
      rw [← margWeight_eq_cellWeight_mul]
      have h1 : ∀ s' : Fin 11,
          trialRadialVal s' (rY + jX) *
            ((fiberSplit (trialAngularList s')).map (fun p =>
              (trialCellMidpoint jX : ℝ) ^ p.1 * trialAngularCell (p.2 : Multiset ℕ) y)).sum =
          ∑ s : Fin 11,
            (1 / (10000000000 : ℝ)) *
              (trialRadialIntVal s' (rY + jX) *
                ((fiberSplit (trialAngularList s')).map (fun p =>
                  if sigIndex p.2 = s then (trialCellMidpoint jX : ℝ) ^ p.1 else 0)).sum *
                trialAngularCell (trialAngularSignature s) y) := by
        intro s'
        rw [trialRadialVal_eq_intVal_div, list_fiberSplit_group, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        ring
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      ring
    · have h' : ¬ inShell (rY + jX) := fun hh => h (hcond.mp hh)
      simp_rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]
      simp only [zero_mul, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_mul, Finset.mul_sum]

/-- Layer kernel `K_ℓ` on cap layer `ℓ : Fin 7`. -/
noncomputable def trialLayerKernel (ℓ : Fin 7) : Fin 11 → ℕ → ℝ :=
  if ℓ.val ≤ 4 then trialKernel012
  else if ℓ.val = 5 then trialKernel01
  else trialKernel0

/-- Exact kernel representation of `trialMarginalOnLayer ℓ y`. -/
lemma trialMarginalOnLayer_eq_kernel (ℓ : Fin 7) (y : Fin 39 → ℕ) :
    trialMarginalOnLayer ℓ y =
      (∏ k : Fin 39, (trialProfileValue (y k) : ℝ)) * (1 / (10000000000 : ℝ)) *
        ∑ s : Fin 11,
          trialLayerKernel ℓ s (∑ k : Fin 39, y k) *
            trialAngularCell (trialAngularSignature s) y := by
  have h0 := trialShellMarginal_eq_kernel 68225 0 89197 (fun r => r ≤ 89196)
    (fun u => by omega) y
  have h1 := trialShellMarginal_eq_kernel 49152 89197 95599 (fun r => 89196 < r ∧ r ≤ 95598)
    (fun u => by omega) y
  have h2 := trialShellMarginal_eq_kernel 46580 95599 98264 (fun r => 95598 < r ∧ r ≤ 98263)
    (fun u => by omega) y
  simp only [Nat.cast_ofNat] at h0 h1 h2
  unfold trialMarginalOnLayer trialLayerKernel
  fin_cases ℓ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨0, by omega⟩ ≤ 68225)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨0, by omega⟩ ≤ 49152)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨0, by omega⟩ ≤ 46580)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : (⟨0, by omega⟩ : Fin 7).val ≤ 4)), h0, h1, h2]
    unfold trialKernel012 trialKernel01 trialKernel0
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨1, by omega⟩ ≤ 68225)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨1, by omega⟩ ≤ 49152)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨1, by omega⟩ ≤ 46580)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : (⟨1, by omega⟩ : Fin 7).val ≤ 4)), h0, h1, h2]
    unfold trialKernel012 trialKernel01 trialKernel0
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨2, by omega⟩ ≤ 68225)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨2, by omega⟩ ≤ 49152)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨2, by omega⟩ ≤ 46580)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : (⟨2, by omega⟩ : Fin 7).val ≤ 4)), h0, h1, h2]
    unfold trialKernel012 trialKernel01 trialKernel0
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨3, by omega⟩ ≤ 68225)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨3, by omega⟩ ≤ 49152)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨3, by omega⟩ ≤ 46580)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : (⟨3, by omega⟩ : Fin 7).val ≤ 4)), h0, h1, h2]
    unfold trialKernel012 trialKernel01 trialKernel0
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨4, by omega⟩ ≤ 68225)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨4, by omega⟩ ≤ 49152)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨4, by omega⟩ ≤ 46580)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : (⟨4, by omega⟩ : Fin 7).val ≤ 4)), h0, h1, h2]
    unfold trialKernel012 trialKernel01 trialKernel0
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨5, by omega⟩ ≤ 68225)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨5, by omega⟩ ≤ 49152)),
        ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ capLayerIdx ⟨5, by omega⟩ ≤ 46580)),
        add_zero,
        ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (⟨5, by omega⟩ : Fin 7).val ≤ 4)),
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : (⟨5, by omega⟩ : Fin 7).val = 5)), h0, h1]
    unfold trialKernel01 trialKernel0
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide : capLayerIdx ⟨6, by omega⟩ ≤ 68225)),
        ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ capLayerIdx ⟨6, by omega⟩ ≤ 49152)),
        ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ capLayerIdx ⟨6, by omega⟩ ≤ 46580)),
        add_zero, add_zero,
        ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (⟨6, by omega⟩ : Fin 7).val ≤ 4)),
        ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (⟨6, by omega⟩ : Fin 7).val = 5)), h0]
    unfold trialKernel0; ring

/-- 39-dimensional single-cap discrete sum with radial-angular weight matrix `W` and weight `f`. -/
noncomputable def jCapSum (N_tr : ℕ) (f : ℕ → ℝ) (W : Fin 11 → Fin 11 → ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range N_tr,
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      W s₁ s₂ r *
        cellMoment 39 (truncSeq N_tr f)
          (trialAngularSignature s₁ + trialAngularSignature s₂) r

/-- Rewrite a single-cap 39-dimensional discrete sum with `trialCellWeight` into `jCapSum`. -/
lemma capDiscreteSum_eq_jCapSum {M N_tr C : ℕ} (hMN : N_tr ≤ M)
    (w : ℕ → ℝ) (hw : ∀ r, N_tr ≤ r → w r = 0)
    (K : Fin 11 → ℕ → ℝ) :
    (∑ y : Fin 39 → Fin M,
      (∏ k : Fin 39, trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) (y k).val) *
        (w (∑ k : Fin 39, (y k).val) *
          ((∏ k : Fin 39, (trialProfileValue (y k).val : ℝ)) * (1 / (10000000000 : ℝ)) *
            ∑ s : Fin 11, K s (∑ k : Fin 39, (y k).val) *
              trialAngularCell (trialAngularSignature s) (fun k => (y k).val)) ^ 2)) =
    (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 *
      jCapSum N_tr (normWeight C) (fun s₁ s₂ r => w r * K s₁ r * K s₂ r) := by
  have hcne : (cNorm : ℝ) ≠ 0 := cNorm_pos.ne'
  set F : (Fin 39 → ℕ) → ℝ := fun y =>
    (∏ k : Fin 39, trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) (y k)) *
      (w (∑ k : Fin 39, y k) *
        ((∏ k : Fin 39, (trialProfileValue (y k) : ℝ)) * (1 / (10000000000 : ℝ)) *
          ∑ s : Fin 11, K s (∑ k : Fin 39, y k) *
            trialAngularCell (trialAngularSignature s) y) ^ 2)
  have hfiber : (∑ y : Fin 39 → Fin M, F (fun k => (y k).val)) =
      ∑ r ∈ Finset.range N_tr,
        ∑ y : Fin 39 → Fin (r + 1),
          if (∑ k : Fin 39, (y k).val) = r then F (fun k => (y k).val) else 0 := by
    have hsplit : (∑ y : Fin 39 → Fin M, F (fun k => (y k).val)) =
        ∑ r ∈ Finset.range N_tr,
          ∑ y : Fin 39 → Fin M,
            if (∑ k : Fin 39, (y k).val) = r then F (fun k => (y k).val) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hlt : (∑ k : Fin 39, (y k).val) < N_tr
      · rw [Finset.sum_eq_single (∑ k : Fin 39, (y k).val)]
        · simp only [↓reduceIte]
        · intro r _ hne; simp only [Ne.symm hne, ↓reduceIte]
        · intro hnot; exact (hnot (Finset.mem_range.mpr hlt)).elim
      · have hw0 : w (∑ k : Fin 39, (y k).val) = 0 := hw _ (by omega)
        have hF0 : F (fun k => (y k).val) = 0 := by
          dsimp [F]; rw [hw0, zero_mul, mul_zero]
        rw [hF0]
        symm
        refine Finset.sum_eq_zero (fun r hr => ?_)
        have hne : (∑ k : Fin 39, (y k).val) ≠ r := by
          rw [Finset.mem_range] at hr; omega
        simp only [hne, ↓reduceIte]
    rw [hsplit]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    let emb : (Fin 39 → Fin (r + 1)) ↪ (Fin 39 → Fin M) :=
      { toFun := fun y k => ⟨(y k).val, by have := (y k).isLt; omega⟩
        inj' := fun y₁ y₂ h => by
          ext k; simpa using congrArg Fin.val (congr_fun h k) }
    symm
    refine Finset.sum_of_injOn emb (fun _ _ _ _ h => emb.injective h)
      (fun _ _ => Finset.mem_univ _) (fun y _ hnot => ?_) (fun _ _ => rfl)
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, not_exists] at hnot
    have hne : (∑ k : Fin 39, (y k).val) ≠ r := by
      intro heq
      apply hnot (fun k => ⟨(y k).val, by
        have hle : (y k).val ≤ ∑ j : Fin 39, (y j).val :=
          Finset.single_le_sum (f := fun j => (y j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        omega⟩)
      ext k; rfl
    simp only [hne, ↓reduceIte]
  change (∑ y : Fin 39 → Fin M, F (fun k => (y k).val)) = _
  rw [hfiber]
  unfold jCapSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [Finset.mem_range] at hr
  have hinner : ∀ y : Fin 39 → Fin (r + 1),
      (if (∑ k : Fin 39, (y k).val) = r then F (fun k => (y k).val) else 0) =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        ((cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2) * (w r * K s₁ r * K s₂ r) *
          (if (∑ k : Fin 39, (y k).val) = r then
            (∏ k : Fin 39, truncSeq N_tr (normWeight C) (y k).val) *
              trialAngularCell (trialAngularSignature s₁ + trialAngularSignature s₂)
                (fun k => (y k).val)
          else 0) := by
    intro y
    by_cases hsum : (∑ k : Fin 39, (y k).val) = r
    · simp only [hsum, ↓reduceIte]
      dsimp only [F]
      rw [hsum]
      have hprod : (∏ k : Fin 39, trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) (y k).val) *
          (∏ k : Fin 39, (trialProfileValue (y k).val : ℝ)) ^ 2 =
          (cNorm : ℝ) ^ 39 * ∏ k : Fin 39, truncSeq N_tr (normWeight C) (y k).val := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        have h39 : (cNorm : ℝ) ^ 39 = ∏ _ : Fin 39, (cNorm : ℝ) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h39, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun k _ => ?_)
        have hlt : (y k).val < N_tr := by have := (y k).isLt; omega
        unfold truncSeq normWeight
        simp only [hlt, ↓reduceIte]
        rw [trialCellWeight_eq_mesh_mul_rhoBar]
        field_simp [hcne]
      have hsq : (∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun k => (y k).val)) ^ 2 =
          ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (K s₁ r * K s₂ r) *
              trialAngularCell (trialAngularSignature s₁ + trialAngularSignature s₂)
                (fun k => (y k).val) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s₂ _ => ?_)
        rw [← trialAngularCell_mul]
        ring
      have hrearr : (∏ k : Fin 39, trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) (y k).val) *
          (w r * ((∏ k : Fin 39, (trialProfileValue (y k).val : ℝ)) * (1 / (10000000000 : ℝ)) *
            ∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun k => (y k).val)) ^ 2) =
          ((∏ k : Fin 39, trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) (y k).val) *
            (∏ k : Fin 39, (trialProfileValue (y k).val : ℝ)) ^ 2) *
          (1 / (10000000000 : ℝ) ^ 2) * w r *
          (∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun k => (y k).val)) ^ 2 := by
        ring
      rw [hrearr, hprod, hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s₂ _ => ?_)
      ring
    · simp only [hsum, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  unfold cellMoment
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

/-- Helper: extend the truncation bound `M` in `layerDiscreteSum` when `F` vanishes beyond `M₁`. -/
lemma layerDiscreteSum_extend (ℓ : Fin 7) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (F : (Fin 39 → ℕ) → ℝ)
    (hsupp : ∀ y : Fin 39 → ℕ, (∃ k : Fin 39, M₁ ≤ y k) → F y = 0) :
    layerDiscreteSum ℓ M₁ F = layerDiscreteSum ℓ M₂ F := by
  have hext : ∀ (c : ℝ),
      (∑ y : Fin 39 → Fin M₁, (∏ k : Fin 39, trialCellWeight c (y k).val) * F (fun k => (y k).val)) =
      (∑ y : Fin 39 → Fin M₂, (∏ k : Fin 39, trialCellWeight c (y k).val) * F (fun k => (y k).val)) := by
    intro c
    let emb : (Fin 39 → Fin M₁) ↪ (Fin 39 → Fin M₂) :=
      { toFun := fun y k => ⟨(y k).val, lt_of_lt_of_le (y k).isLt hM⟩
        inj' := fun y₁ y₂ h => by
          ext k; simpa using congrArg Fin.val (congr_fun h k) }
    refine Finset.sum_of_injOn emb (fun _ _ _ _ h => emb.injective h)
      (fun _ _ => Finset.mem_univ _) (fun y _ hnot => ?_) (fun _ _ => rfl)
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, not_exists] at hnot
    have hex : ∃ k : Fin 39, M₁ ≤ (y k).val := by
      by_contra hall
      push Not at hall
      exact hnot (fun k => ⟨(y k).val, hall k⟩) (by ext k; rfl)
    rw [hsupp (fun k => (y k).val) hex, mul_zero]
  unfold layerDiscreteSum
  split_ifs
  · rw [hext, hext]
  · rw [hext]

/-- Exact rational weights in the 7-cap telescoping of `trialJLambdaH`. -/
noncomputable def jAlphaPlus : ℝ := 4955584887 / 5000000000
noncomputable def jAlphaTail : ℝ := -843183 / 1000000000
noncomputable def jC0 : ℝ := 44415113 / 5000000000
noncomputable def jC1 : ℝ := 2479900401 / 2500000000
noncomputable def jC2 : ℝ := 843183 / 1000000000

/-- Main radial weight on `[0, 98264)`: `+1` on `[0, 84931)`, `+jAlphaPlus` on `[84931, 85162)`,
`-jC2` on `[85162, 98264)`. -/
noncomputable def jMainMask (r : ℕ) : ℝ :=
  if r < 84931 then 1
  else if r < 85162 then jAlphaPlus
  else if r < 98264 then -jC2
  else 0

/-- Radial-angular weight matrices for the 7 single-cap terms of `trialJLambdaH`. -/
noncomputable def jWeight68225 (s₁ s₂ : Fin 11) (r : ℕ) : ℝ :=
  jMainMask r * trialKernel0 s₁ r * trialKernel0 s₂ r

noncomputable def jWeight49152 (s₁ s₂ : Fin 11) (r : ℕ) : ℝ :=
  jMainMask r * trialKernel01 s₁ r * trialKernel01 s₂ r -
  jMainMask r * trialKernel0 s₁ r * trialKernel0 s₂ r

noncomputable def jWeight46580 (s₁ s₂ : Fin 11) (r : ℕ) : ℝ :=
  jMainMask r * trialKernel012 s₁ r * trialKernel012 s₂ r -
  jMainMask r * trialKernel01 s₁ r * trialKernel01 s₂ r

noncomputable def jWeight44976 (s₁ s₂ : Fin 11) (r : ℕ) : ℝ :=
  (if 85162 ≤ r ∧ r < 87250 then jC1 else 0) * trialKernel012 s₁ r * trialKernel012 s₂ r

noncomputable def jWeight35419 (s₁ s₂ : Fin 11) (r : ℕ) : ℝ :=
  (if 87250 ≤ r ∧ r < 89915 then jC1 else 0) * trialKernel012 s₁ r * trialKernel012 s₂ r

noncomputable def jWeight44781 (s₁ s₂ : Fin 11) (r : ℕ) : ℝ :=
  (if 84931 ≤ r ∧ r < 87195 then jC0 else 0) * trialKernel012 s₁ r * trialKernel012 s₂ r

noncomputable def jWeight35265 (s₁ s₂ : Fin 11) (r : ℕ) : ℝ :=
  (if 87195 ≤ r ∧ r < 89525 then jC0 else 0) * trialKernel012 s₁ r * trialKernel012 s₂ r

/-- Combined radial mask weight on layer `ℓ` for `trialJLambdaH`. -/
noncomputable def jCombinedMask (ℓ : Fin 7) (r : ℕ) : ℝ :=
  trialBaseMaskOnLayer ℓ r +
    jAlphaPlus * (trialEnlargedMaskOnLayer ℓ r * (1 - trialBaseMaskOnLayer ℓ r)) +
    jAlphaTail * (trialFullMaskOnLayer ℓ r * (1 - trialEnlargedMaskOnLayer ℓ r))

private lemma trialBaseMaskOnLayer_eq (ℓ : Fin 7) (c T : ℕ) (hc : capLayerIdx ℓ = c)
    (hiff : ∀ r, (r ≤ 89524 ∧ c ≤ trialBaseCapIdx r) ↔ r ≤ T) (r : ℕ) :
    trialBaseMaskOnLayer ℓ r = if r ≤ T then 1 else 0 := by
  unfold trialBaseMaskOnLayer
  rw [hc, if_congr (hiff r) rfl rfl]

private lemma trialEnlargedMaskOnLayer_eq (ℓ : Fin 7) (c T : ℕ) (hc : capLayerIdx ℓ = c)
    (hiff : ∀ r, (r ≤ 89914 ∧ c ≤ trialEnlargedCapIdx r) ↔ r ≤ T) (r : ℕ) :
    trialEnlargedMaskOnLayer ℓ r = if r ≤ T then 1 else 0 := by
  unfold trialEnlargedMaskOnLayer
  rw [hc, if_congr (hiff r) rfl rfl]

private lemma trialFullMaskOnLayer_eq (ℓ : Fin 7) (r : ℕ) :
    trialFullMaskOnLayer ℓ r = if r ≤ 98263 then 1 else 0 := by
  unfold trialFullMaskOnLayer
  have hc : capLayerIdx ℓ ≤ 68225 := by fin_cases ℓ <;> decide
  exact if_congr (and_iff_left hc) rfl rfl

private lemma jCombinedMask_values (r : ℕ) :
    (jCombinedMask 0 r - jCombinedMask 1 r = if 87195 ≤ r ∧ r < 89525 then jC0 else 0) ∧
    (jCombinedMask 1 r - jCombinedMask 2 r = if 87250 ≤ r ∧ r < 89915 then jC1 else 0) ∧
    (jCombinedMask 2 r - jCombinedMask 3 r = if 84931 ≤ r ∧ r < 87195 then jC0 else 0) ∧
    (jCombinedMask 3 r - jCombinedMask 4 r = if 85162 ≤ r ∧ r < 87250 then jC1 else 0) ∧
    (jCombinedMask 4 r = jMainMask r) ∧
    (jCombinedMask 5 r = jMainMask r) ∧
    (jCombinedMask 6 r = jMainMask r) := by
  have hb0 : trialBaseMaskOnLayer 0 r = if r ≤ 89524 then 1 else 0 :=
    trialBaseMaskOnLayer_eq 0 35265 89524 rfl (fun k => by unfold trialBaseCapIdx; split_ifs <;> omega) r
  have hb1 : trialBaseMaskOnLayer 1 r = if r ≤ 87194 then 1 else 0 :=
    trialBaseMaskOnLayer_eq 1 35419 87194 rfl (fun k => by unfold trialBaseCapIdx; split_ifs <;> omega) r
  have hb2 : trialBaseMaskOnLayer 2 r = if r ≤ 87194 then 1 else 0 :=
    trialBaseMaskOnLayer_eq 2 44781 87194 rfl (fun k => by unfold trialBaseCapIdx; split_ifs <;> omega) r
  have hb3 : trialBaseMaskOnLayer 3 r = if r ≤ 84930 then 1 else 0 :=
    trialBaseMaskOnLayer_eq 3 44976 84930 rfl (fun k => by unfold trialBaseCapIdx; split_ifs <;> omega) r
  have hb4 : trialBaseMaskOnLayer 4 r = if r ≤ 84930 then 1 else 0 :=
    trialBaseMaskOnLayer_eq 4 46580 84930 rfl (fun k => by unfold trialBaseCapIdx; split_ifs <;> omega) r
  have hb5 : trialBaseMaskOnLayer 5 r = if r ≤ 84930 then 1 else 0 :=
    trialBaseMaskOnLayer_eq 5 49152 84930 rfl (fun k => by unfold trialBaseCapIdx; split_ifs <;> omega) r
  have hb6 : trialBaseMaskOnLayer 6 r = if r ≤ 84930 then 1 else 0 :=
    trialBaseMaskOnLayer_eq 6 68225 84930 rfl (fun k => by unfold trialBaseCapIdx; split_ifs <;> omega) r
  have he0 : trialEnlargedMaskOnLayer 0 r = if r ≤ 89914 then 1 else 0 :=
    trialEnlargedMaskOnLayer_eq 0 35265 89914 rfl (fun k => by unfold trialEnlargedCapIdx; split_ifs <;> omega) r
  have he1 : trialEnlargedMaskOnLayer 1 r = if r ≤ 89914 then 1 else 0 :=
    trialEnlargedMaskOnLayer_eq 1 35419 89914 rfl (fun k => by unfold trialEnlargedCapIdx; split_ifs <;> omega) r
  have he2 : trialEnlargedMaskOnLayer 2 r = if r ≤ 87249 then 1 else 0 :=
    trialEnlargedMaskOnLayer_eq 2 44781 87249 rfl (fun k => by unfold trialEnlargedCapIdx; split_ifs <;> omega) r
  have he3 : trialEnlargedMaskOnLayer 3 r = if r ≤ 87249 then 1 else 0 :=
    trialEnlargedMaskOnLayer_eq 3 44976 87249 rfl (fun k => by unfold trialEnlargedCapIdx; split_ifs <;> omega) r
  have he4 : trialEnlargedMaskOnLayer 4 r = if r ≤ 85161 then 1 else 0 :=
    trialEnlargedMaskOnLayer_eq 4 46580 85161 rfl (fun k => by unfold trialEnlargedCapIdx; split_ifs <;> omega) r
  have he5 : trialEnlargedMaskOnLayer 5 r = if r ≤ 85161 then 1 else 0 :=
    trialEnlargedMaskOnLayer_eq 5 49152 85161 rfl (fun k => by unfold trialEnlargedCapIdx; split_ifs <;> omega) r
  have he6 : trialEnlargedMaskOnLayer 6 r = if r ≤ 85161 then 1 else 0 :=
    trialEnlargedMaskOnLayer_eq 6 68225 85161 rfl (fun k => by unfold trialEnlargedCapIdx; split_ifs <;> omega) r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold jCombinedMask jAlphaPlus jAlphaTail jC0
    rw [hb0, hb1, he0, he1, trialFullMaskOnLayer_eq, trialFullMaskOnLayer_eq]
    split_ifs <;> first | omega | norm_num
  · unfold jCombinedMask jAlphaPlus jAlphaTail jC1
    rw [hb1, hb2, he1, he2, trialFullMaskOnLayer_eq, trialFullMaskOnLayer_eq]
    split_ifs <;> first | omega | norm_num
  · unfold jCombinedMask jAlphaPlus jAlphaTail jC0
    rw [hb2, hb3, he2, he3, trialFullMaskOnLayer_eq, trialFullMaskOnLayer_eq]
    split_ifs <;> first | omega | norm_num
  · unfold jCombinedMask jAlphaPlus jAlphaTail jC1
    rw [hb3, hb4, he3, he4, trialFullMaskOnLayer_eq, trialFullMaskOnLayer_eq]
    split_ifs <;> first | omega | norm_num
  · unfold jCombinedMask jMainMask jAlphaPlus jAlphaTail jC2
    rw [hb4, he4, trialFullMaskOnLayer_eq]
    split_ifs <;> first | omega | norm_num
  · unfold jCombinedMask jMainMask jAlphaPlus jAlphaTail jC2
    rw [hb5, he5, trialFullMaskOnLayer_eq]
    split_ifs <;> first | omega | norm_num
  · unfold jCombinedMask jMainMask jAlphaPlus jAlphaTail jC2
    rw [hb6, he6, trialFullMaskOnLayer_eq]
    split_ifs <;> first | omega | norm_num

private noncomputable def jCapS (C : ℕ) (G : (Fin 39 → ℕ) → ℝ) : ℝ :=
  ∑ y : Fin 39 → Fin 98264,
    (∏ k : Fin 39, trialCellWeight ((C : ℝ) * (trialMesh : ℝ)) (y k).val) * G (fun k => (y k).val)

private lemma jCapS_lin3 (C : ℕ) (a b : ℝ) (G₁ G₂ G₃ : (Fin 39 → ℕ) → ℝ) :
    jCapS C (fun y => G₁ y + a * G₂ y + b * G₃ y) =
      jCapS C G₁ + a * jCapS C G₂ + b * jCapS C G₃ := by
  unfold jCapS
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

private lemma jCapS_sub (C : ℕ) (G₁ G₂ : (Fin 39 → ℕ) → ℝ) :
    jCapS C (fun y => G₁ y - G₂ y) = jCapS C G₁ - jCapS C G₂ := by
  unfold jCapS
  simp_rw [mul_sub, Finset.sum_sub_distrib]

private lemma jCapS_congr (C : ℕ) {G₁ G₂ : (Fin 39 → ℕ) → ℝ} (h : ∀ y, G₁ y = G₂ y) :
    jCapS C G₁ = jCapS C G₂ := by
  have : G₁ = G₂ := funext h
  rw [this]

/-- Exact 7-cap discrete reduction of `PrimeGap186.trialJLambdaH`. -/
theorem trialJLambdaH_eq_seven_caps :
    PrimeGap186.trialJLambdaH =
      (40 / ((cNorm : ℝ) * (10000000000 : ℝ) ^ 2)) *
        ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 *
        (jCapSum 98264 (normWeight 68225) jWeight68225 +
         jCapSum 98264 (normWeight 49152) jWeight49152 +
         jCapSum 98264 (normWeight 46580) jWeight46580 +
         jCapSum 87250 (normWeight 44976) jWeight44976 +
         jCapSum 89915 (normWeight 35419) jWeight35419 +
         jCapSum 87195 (normWeight 44781) jWeight44781 +
         jCapSum 89525 (normWeight 35265) jWeight35265) := by
  unfold PrimeGap186.trialJLambdaH
  rw [trialJ0_eq_discrete, trialJPlus_eq_discrete, trialJTail_eq_discrete]
  have hαp : ((2479900401 / 2500000000 : ℝ) + (-843183 / 1000000000 : ℝ)) = jAlphaPlus := by
    unfold jAlphaPlus; norm_num
  have hαt : (-843183 / 1000000000 : ℝ) = jAlphaTail := rfl
  rw [hαp, hαt]
  -- Extend J0 (89525) and JPlus (89915) to common truncation M = 98264
  have hJ0_ext : ∀ ℓ : Fin 7,
      layerDiscreteSum ℓ 89525 (fun y =>
        trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2) =
      layerDiscreteSum ℓ 98264 (fun y =>
        trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2) := fun ℓ =>
    layerDiscreteSum_extend ℓ (by omega) _ (fun y ⟨k, hk⟩ => by
      have hge : 89525 ≤ ∑ j : Fin 39, y j :=
        hk.trans (Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
      unfold trialBaseMaskOnLayer
      have hnot : ¬ (∑ j : Fin 39, y j) ≤ 89524 := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot h.1)), zero_mul])
  have hJP_ext : ∀ ℓ : Fin 7,
      layerDiscreteSum ℓ 89915 (fun y =>
        trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k)) * trialMarginalOnLayer ℓ y ^ 2) =
      layerDiscreteSum ℓ 98264 (fun y =>
        trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k)) * trialMarginalOnLayer ℓ y ^ 2) := fun ℓ =>
    layerDiscreteSum_extend ℓ (by omega) _ (fun y ⟨k, hk⟩ => by
      have hge : 89915 ≤ ∑ j : Fin 39, y j :=
        hk.trans (Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
      unfold trialEnlargedMaskOnLayer
      have hnot : ¬ (∑ j : Fin 39, y j) ≤ 89914 := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnot h.1)), zero_mul, zero_mul])
  simp_rw [hJ0_ext, hJP_ext]
  have hlayer_S : ∀ (ℓ : Fin 7) (G : (Fin 39 → ℕ) → ℝ),
      layerDiscreteSum ℓ 98264 G =
        if h : 0 < ℓ.val then
          jCapS (capLayerIdx ℓ) G - jCapS (capLayerIdx ⟨ℓ.val - 1, by omega⟩) G
        else jCapS (capLayerIdx ℓ) G := fun _ _ => rfl
  -- Combine the three layer sums into one sum over Fin 7 with jCombinedMask
  have hcomb_layer : ∀ ℓ : Fin 7,
      layerDiscreteSum ℓ 98264 (fun y =>
        trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2) +
      jAlphaPlus * layerDiscreteSum ℓ 98264 (fun y =>
        trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k)) * trialMarginalOnLayer ℓ y ^ 2) +
      jAlphaTail * layerDiscreteSum ℓ 98264 (fun y =>
        trialFullMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k)) * trialMarginalOnLayer ℓ y ^ 2) =
      layerDiscreteSum ℓ 98264 (fun y =>
        jCombinedMask ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2) := by
    intro ℓ
    let G₁ : (Fin 39 → ℕ) → ℝ := fun y =>
      trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2
    let G₂ : (Fin 39 → ℕ) → ℝ := fun y =>
      trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k) *
        (1 - trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k)) * trialMarginalOnLayer ℓ y ^ 2
    let G₃ : (Fin 39 → ℕ) → ℝ := fun y =>
      trialFullMaskOnLayer ℓ (∑ k : Fin 39, y k) *
        (1 - trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k)) * trialMarginalOnLayer ℓ y ^ 2
    have hpt : (fun y : Fin 39 → ℕ =>
        jCombinedMask ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2) =
        fun y => G₁ y + jAlphaPlus * G₂ y + jAlphaTail * G₃ y := by
      ext y; dsimp only [G₁, G₂, G₃]; unfold jCombinedMask; ring
    change layerDiscreteSum ℓ 98264 G₁ + jAlphaPlus * layerDiscreteSum ℓ 98264 G₂ +
        jAlphaTail * layerDiscreteSum ℓ 98264 G₃ = _
    rw [hpt, hlayer_S, hlayer_S, hlayer_S, hlayer_S]
    split_ifs
    · rw [jCapS_lin3 (capLayerIdx ℓ) jAlphaPlus jAlphaTail G₁ G₂ G₃,
          jCapS_lin3 (capLayerIdx ⟨ℓ.val - 1, by omega⟩) jAlphaPlus jAlphaTail G₁ G₂ G₃]
      ring
    · rw [jCapS_lin3 (capLayerIdx ℓ) jAlphaPlus jAlphaTail G₁ G₂ G₃]
  have hcomb :
      (40 * ∑ ℓ : Fin 7, layerDiscreteSum ℓ 98264 (fun y =>
        trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2)) /
        trialPhysicalNormalizer +
      jAlphaPlus * ((40 * ∑ ℓ : Fin 7, layerDiscreteSum ℓ 98264 (fun y =>
        trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k)) * trialMarginalOnLayer ℓ y ^ 2)) /
        trialPhysicalNormalizer) +
      jAlphaTail * ((40 * ∑ ℓ : Fin 7, layerDiscreteSum ℓ 98264 (fun y =>
        trialFullMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k)) * trialMarginalOnLayer ℓ y ^ 2)) /
        trialPhysicalNormalizer) =
      (40 / trialPhysicalNormalizer) *
        ∑ ℓ : Fin 7, layerDiscreteSum ℓ 98264 (fun y =>
          jCombinedMask ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2) := by
    have hsum : (∑ ℓ : Fin 7, layerDiscreteSum ℓ 98264 (fun y =>
        trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2)) +
      jAlphaPlus * (∑ ℓ : Fin 7, layerDiscreteSum ℓ 98264 (fun y =>
        trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialBaseMaskOnLayer ℓ (∑ k : Fin 39, y k)) * trialMarginalOnLayer ℓ y ^ 2)) +
      jAlphaTail * (∑ ℓ : Fin 7, layerDiscreteSum ℓ 98264 (fun y =>
        trialFullMaskOnLayer ℓ (∑ k : Fin 39, y k) *
          (1 - trialEnlargedMaskOnLayer ℓ (∑ k : Fin 39, y k)) * trialMarginalOnLayer ℓ y ^ 2)) =
      ∑ ℓ : Fin 7, layerDiscreteSum ℓ 98264 (fun y =>
        jCombinedMask ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun ℓ _ => hcomb_layer ℓ)
    rw [← hsum]; ring
  rw [hcomb]
  -- Telescope the 7 layers into 7 single-cap sums S C
  have hM0 : ∀ y, trialMarginalOnLayer 0 y = trialMarginalOnLayer 4 y := by
    intro y; rw [trialMarginalOnLayer_eq_kernel, trialMarginalOnLayer_eq_kernel]; rfl
  have hM1 : ∀ y, trialMarginalOnLayer 1 y = trialMarginalOnLayer 4 y := by
    intro y; rw [trialMarginalOnLayer_eq_kernel, trialMarginalOnLayer_eq_kernel]; rfl
  have hM2 : ∀ y, trialMarginalOnLayer 2 y = trialMarginalOnLayer 4 y := by
    intro y; rw [trialMarginalOnLayer_eq_kernel, trialMarginalOnLayer_eq_kernel]; rfl
  have hM3 : ∀ y, trialMarginalOnLayer 3 y = trialMarginalOnLayer 4 y := by
    intro y; rw [trialMarginalOnLayer_eq_kernel, trialMarginalOnLayer_eq_kernel]; rfl
  have htelescope :
      (∑ ℓ : Fin 7, layerDiscreteSum ℓ 98264 (fun y =>
        jCombinedMask ℓ (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2)) =
      jCapS 68225 (fun y => jMainMask (∑ k : Fin 39, y k) * trialMarginalOnLayer 6 y ^ 2) +
      (jCapS 49152 (fun y => jMainMask (∑ k : Fin 39, y k) * trialMarginalOnLayer 5 y ^ 2) -
       jCapS 49152 (fun y => jMainMask (∑ k : Fin 39, y k) * trialMarginalOnLayer 6 y ^ 2)) +
      (jCapS 46580 (fun y => jMainMask (∑ k : Fin 39, y k) * trialMarginalOnLayer 4 y ^ 2) -
       jCapS 46580 (fun y => jMainMask (∑ k : Fin 39, y k) * trialMarginalOnLayer 5 y ^ 2)) +
      jCapS 44976 (fun y => (if 85162 ≤ (∑ k : Fin 39, y k) ∧ (∑ k : Fin 39, y k) < 87250 then jC1 else 0) *
        trialMarginalOnLayer 4 y ^ 2) +
      jCapS 35419 (fun y => (if 87250 ≤ (∑ k : Fin 39, y k) ∧ (∑ k : Fin 39, y k) < 89915 then jC1 else 0) *
        trialMarginalOnLayer 4 y ^ 2) +
      jCapS 44781 (fun y => (if 84931 ≤ (∑ k : Fin 39, y k) ∧ (∑ k : Fin 39, y k) < 87195 then jC0 else 0) *
        trialMarginalOnLayer 4 y ^ 2) +
      jCapS 35265 (fun y => (if 87195 ≤ (∑ k : Fin 39, y k) ∧ (∑ k : Fin 39, y k) < 89525 then jC0 else 0) *
        trialMarginalOnLayer 4 y ^ 2) := by
    rw [Fin.sum_univ_seven]
    simp only [hlayer_S,
      show (0 : Fin 7).val = 0 from rfl, show (1 : Fin 7).val = 1 from rfl,
      show (2 : Fin 7).val = 2 from rfl, show (3 : Fin 7).val = 3 from rfl,
      show (4 : Fin 7).val = 4 from rfl, show (5 : Fin 7).val = 5 from rfl,
      show (6 : Fin 7).val = 6 from rfl,
      Nat.lt_irrefl, Nat.zero_lt_succ, ↓reduceDIte,
      show (⟨1 - 1, by omega⟩ : Fin 7) = 0 from rfl,
      show (⟨2 - 1, by omega⟩ : Fin 7) = 1 from rfl,
      show (⟨3 - 1, by omega⟩ : Fin 7) = 2 from rfl,
      show (⟨4 - 1, by omega⟩ : Fin 7) = 3 from rfl,
      show (⟨5 - 1, by omega⟩ : Fin 7) = 4 from rfl,
      show (⟨6 - 1, by omega⟩ : Fin 7) = 5 from rfl,
      show capLayerIdx 0 = 35265 from rfl,
      show capLayerIdx 1 = 35419 from rfl,
      show capLayerIdx 2 = 44781 from rfl,
      show capLayerIdx 3 = 44976 from rfl,
      show capLayerIdx 4 = 46580 from rfl,
      show capLayerIdx 5 = 49152 from rfl,
      show capLayerIdx 6 = 68225 from rfl]
    simp_rw [hM0, hM1, hM2, hM3]
    have h4 : (fun y : Fin 39 → ℕ => jCombinedMask 4 (∑ k : Fin 39, y k) * trialMarginalOnLayer 4 y ^ 2) =
        fun y => jMainMask (∑ k : Fin 39, y k) * trialMarginalOnLayer 4 y ^ 2 := by
      ext y; rw [(jCombinedMask_values _).2.2.2.2.1]
    have h5 : (fun y : Fin 39 → ℕ => jCombinedMask 5 (∑ k : Fin 39, y k) * trialMarginalOnLayer 5 y ^ 2) =
        fun y => jMainMask (∑ k : Fin 39, y k) * trialMarginalOnLayer 5 y ^ 2 := by
      ext y; rw [(jCombinedMask_values _).2.2.2.2.2.1]
    have h6 : (fun y : Fin 39 → ℕ => jCombinedMask 6 (∑ k : Fin 39, y k) * trialMarginalOnLayer 6 y ^ 2) =
        fun y => jMainMask (∑ k : Fin 39, y k) * trialMarginalOnLayer 6 y ^ 2 := by
      ext y; rw [(jCombinedMask_values _).2.2.2.2.2.2]
    rw [h4, h5, h6]
    have hd01 : jCapS 35265 (fun y => jCombinedMask 0 (∑ k : Fin 39, y k) * trialMarginalOnLayer 4 y ^ 2) -
        jCapS 35265 (fun y => jCombinedMask 1 (∑ k : Fin 39, y k) * trialMarginalOnLayer 4 y ^ 2) =
        jCapS 35265 (fun y => (if 87195 ≤ (∑ k : Fin 39, y k) ∧ (∑ k : Fin 39, y k) < 89525 then jC0 else 0) *
          trialMarginalOnLayer 4 y ^ 2) := by
      rw [← jCapS_sub]
      exact jCapS_congr 35265 (fun y => by rw [← sub_mul, (jCombinedMask_values _).1])
    have hd12 : jCapS 35419 (fun y => jCombinedMask 1 (∑ k : Fin 39, y k) * trialMarginalOnLayer 4 y ^ 2) -
        jCapS 35419 (fun y => jCombinedMask 2 (∑ k : Fin 39, y k) * trialMarginalOnLayer 4 y ^ 2) =
        jCapS 35419 (fun y => (if 87250 ≤ (∑ k : Fin 39, y k) ∧ (∑ k : Fin 39, y k) < 89915 then jC1 else 0) *
          trialMarginalOnLayer 4 y ^ 2) := by
      rw [← jCapS_sub]
      exact jCapS_congr 35419 (fun y => by rw [← sub_mul, (jCombinedMask_values _).2.1])
    have hd23 : jCapS 44781 (fun y => jCombinedMask 2 (∑ k : Fin 39, y k) * trialMarginalOnLayer 4 y ^ 2) -
        jCapS 44781 (fun y => jCombinedMask 3 (∑ k : Fin 39, y k) * trialMarginalOnLayer 4 y ^ 2) =
        jCapS 44781 (fun y => (if 84931 ≤ (∑ k : Fin 39, y k) ∧ (∑ k : Fin 39, y k) < 87195 then jC0 else 0) *
          trialMarginalOnLayer 4 y ^ 2) := by
      rw [← jCapS_sub]
      exact jCapS_congr 44781 (fun y => by rw [← sub_mul, (jCombinedMask_values _).2.2.1])
    have hd34 : jCapS 44976 (fun y => jCombinedMask 3 (∑ k : Fin 39, y k) * trialMarginalOnLayer 4 y ^ 2) -
        jCapS 44976 (fun y => jMainMask (∑ k : Fin 39, y k) * trialMarginalOnLayer 4 y ^ 2) =
        jCapS 44976 (fun y => (if 85162 ≤ (∑ k : Fin 39, y k) ∧ (∑ k : Fin 39, y k) < 87250 then jC1 else 0) *
          trialMarginalOnLayer 4 y ^ 2) := by
      rw [← jCapS_sub]
      exact jCapS_congr 44976 (fun y => by
        rw [← sub_mul, ← (jCombinedMask_values _).2.2.2.2.1, (jCombinedMask_values _).2.2.2.1])
    linarith only [hd01, hd12, hd23, hd34]
  rw [htelescope]
  -- Convert each of the 7 S-terms to jCapSum using capDiscreteSum_eq_jCapSum
  have hS_to_jCap : ∀ (C N_tr : ℕ) (hN : N_tr ≤ 98264) (w : ℕ → ℝ) (hw : ∀ r, N_tr ≤ r → w r = 0)
      (ℓ : Fin 7),
      jCapS C (fun y => w (∑ k : Fin 39, y k) * trialMarginalOnLayer ℓ y ^ 2) =
      (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 *
        jCapSum N_tr (normWeight C) (fun s₁ s₂ r => w r * trialLayerKernel ℓ s₁ r * trialLayerKernel ℓ s₂ r) := by
    intro C N_tr hN w hw ℓ
    rw [jCapS_congr C (fun y => by rw [trialMarginalOnLayer_eq_kernel ℓ y])]
    unfold jCapS
    exact capDiscreteSum_eq_jCapSum hN w hw (trialLayerKernel ℓ)
  have hmain_supp : ∀ r, 98264 ≤ r → jMainMask r = 0 := by
    intro r hr; unfold jMainMask; split_ifs <;> first | omega | rfl
  have h1 := hS_to_jCap 68225 98264 le_rfl jMainMask hmain_supp 6
  have h2a := hS_to_jCap 49152 98264 le_rfl jMainMask hmain_supp 5
  have h2b := hS_to_jCap 49152 98264 le_rfl jMainMask hmain_supp 6
  have h3a := hS_to_jCap 46580 98264 le_rfl jMainMask hmain_supp 4
  have h3b := hS_to_jCap 46580 98264 le_rfl jMainMask hmain_supp 5
  have h4 := hS_to_jCap 44976 87250 (by omega)
    (fun r => if 85162 ≤ r ∧ r < 87250 then jC1 else 0) (fun r hr => by split_ifs <;> first | omega | rfl) 4
  have h5 := hS_to_jCap 35419 89915 (by omega)
    (fun r => if 87250 ≤ r ∧ r < 89915 then jC1 else 0) (fun r hr => by split_ifs <;> first | omega | rfl) 4
  have h6 := hS_to_jCap 44781 87195 (by omega)
    (fun r => if 84931 ≤ r ∧ r < 87195 then jC0 else 0) (fun r hr => by split_ifs <;> first | omega | rfl) 4
  have h7 := hS_to_jCap 35265 89525 (by omega)
    (fun r => if 87195 ≤ r ∧ r < 89525 then jC0 else 0) (fun r hr => by split_ifs <;> first | omega | rfl) 4
  have hjCap_sub : ∀ (N_tr : ℕ) (f : ℕ → ℝ) (W₁ W₂ : Fin 11 → Fin 11 → ℕ → ℝ),
      jCapSum N_tr f W₁ - jCapSum N_tr f W₂ =
      jCapSum N_tr f (fun s₁ s₂ r => W₁ s₁ s₂ r - W₂ s₁ s₂ r) := by
    intro N_tr f W₁ W₂
    unfold jCapSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    ring
  rw [h1, h2a, h2b, h3a, h3b, h4, h5, h6, h7]
  have hK4 : trialLayerKernel 4 = trialKernel012 := rfl
  have hK5 : trialLayerKernel 5 = trialKernel01 := rfl
  have hK6 : trialLayerKernel 6 = trialKernel0 := rfl
  rw [hK4, hK5, hK6]
  have h2_eq :
      (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 *
        jCapSum 98264 (normWeight 49152) (fun s₁ s₂ r => jMainMask r * trialKernel01 s₁ r * trialKernel01 s₂ r) -
      (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 *
        jCapSum 98264 (normWeight 49152) (fun s₁ s₂ r => jMainMask r * trialKernel0 s₁ r * trialKernel0 s₂ r) =
      (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 *
        jCapSum 98264 (normWeight 49152) jWeight49152 := by
    rw [← mul_sub, hjCap_sub]; rfl
  have h3_eq :
      (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 *
        jCapSum 98264 (normWeight 46580) (fun s₁ s₂ r => jMainMask r * trialKernel012 s₁ r * trialKernel012 s₂ r) -
      (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 *
        jCapSum 98264 (normWeight 46580) (fun s₁ s₂ r => jMainMask r * trialKernel01 s₁ r * trialKernel01 s₂ r) =
      (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 *
        jCapSum 98264 (normWeight 46580) jWeight46580 := by
    rw [← mul_sub, hjCap_sub]; rfl
  rw [h2_eq, h3_eq]
  change (40 / trialPhysicalNormalizer) *
      ((cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 * jCapSum 98264 (normWeight 68225) jWeight68225 +
       (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 * jCapSum 98264 (normWeight 49152) jWeight49152 +
       (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 * jCapSum 98264 (normWeight 46580) jWeight46580 +
       (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 * jCapSum 87250 (normWeight 44976) jWeight44976 +
       (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 * jCapSum 89915 (normWeight 35419) jWeight35419 +
       (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 * jCapSum 87195 (normWeight 44781) jWeight44781 +
       (cNorm : ℝ) ^ 39 / (10000000000 : ℝ) ^ 2 * jCapSum 89525 (normWeight 35265) jWeight35265) = _
  unfold trialPhysicalNormalizer
  have hcne : (cNorm : ℝ) ≠ 0 := cNorm_pos.ne'
  rw [div_pow]
  field_simp [hcne]

/-- Monotonicity of `jCapSum` for nonnegative radial masks `w` and squared kernels `K s₁ r * K s₂ r`:
replacing `f` by any `0 ≤ g ≤ f` lowers `jCapSum`. -/
lemma jCapSum_mono_weight {N_tr : ℕ} {f g : ℕ → ℝ}
    (hg_nn : ∀ j, 0 ≤ g j) (hg_le : ∀ j, g j ≤ f j)
    (w : ℕ → ℝ) (hw_nn : ∀ r, 0 ≤ w r) (K : Fin 11 → ℕ → ℝ) :
    jCapSum N_tr g (fun s₁ s₂ r => w r * K s₁ r * K s₂ r) ≤
    jCapSum N_tr f (fun s₁ s₂ r => w r * K s₁ r * K s₂ r) := by
  unfold jCapSum
  refine Finset.sum_le_sum (fun r _ => ?_)
  have hrew : ∀ (h : ℕ → ℝ),
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (w r * K s₁ r * K s₂ r) *
          cellMoment 39 (truncSeq N_tr h) (trialAngularSignature s₁ + trialAngularSignature s₂) r) =
      ∑ y : Fin 39 → Fin (r + 1),
        if (∑ k : Fin 39, (y k).val) = r then
          (∏ k : Fin 39, truncSeq N_tr h (y k).val) *
            (w r * (∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun k => (y k).val)) ^ 2)
        else 0 := by
    intro h
    have hinner : ∀ y : Fin 39 → Fin (r + 1),
        (if (∑ k : Fin 39, (y k).val) = r then
          (∏ k : Fin 39, truncSeq N_tr h (y k).val) *
            (w r * (∑ s : Fin 11, K s r * trialAngularCell (trialAngularSignature s) (fun k => (y k).val)) ^ 2)
        else 0) =
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (w r * K s₁ r * K s₂ r) *
            (if (∑ k : Fin 39, (y k).val) = r then
              (∏ k : Fin 39, truncSeq N_tr h (y k).val) *
                trialAngularCell (trialAngularSignature s₁ + trialAngularSignature s₂) (fun k => (y k).val)
            else 0) := by
      intro y
      by_cases hsum : (∑ k : Fin 39, (y k).val) = r
      · simp only [hsum, ↓reduceIte]
        rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s₁ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s₂ _ => ?_)
        rw [← trialAngularCell_mul]; ring
      · simp only [hsum, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    symm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    unfold cellMoment
    rw [Finset.mul_sum]
  rw [hrew g, hrew f]
  refine Finset.sum_le_sum (fun y _ => ?_)
  split_ifs
  · refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hw_nn r) (sq_nonneg _))
    have hprod_le : ∀ (s : Finset (Fin 39)),
        (∏ k ∈ s, truncSeq N_tr g (y k).val) ≤ ∏ k ∈ s, truncSeq N_tr f (y k).val := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          refine mul_le_mul ?_ ih (Finset.prod_nonneg (fun k _ => truncSeq_nonneg hg_nn _))
            (truncSeq_nonneg (fun j => (hg_nn j).trans (hg_le j)) _)
          unfold truncSeq
          split_ifs
          · exact hg_le _
          · exact le_rfl
    exact hprod_le Finset.univ
  · exact le_rfl

/-- Analytic lower-bound Dickman weight on `[2*C, ∞)`: replaces `rhoBar C j` by
`max 0 (1 - log ((j + 1) / C))` for `j ≥ 2 * C`. -/
noncomputable def rhoBarLo (C j : ℕ) : ℝ :=
  if j < 2 * C then rhoBar C j
  else max 0 (1 - Real.log (((j + 1 : ℕ) : ℝ) / (C : ℝ)))

lemma rhoBarLo_nonneg (C j : ℕ) : 0 ≤ rhoBarLo C j := by
  unfold rhoBarLo
  split_ifs
  · exact rhoBar_nonneg C j
  · exact le_max_left _ _

lemma rhoBarLo_le_rhoBar {C : ℕ} (hC : 0 < C) (j : ℕ) : rhoBarLo C j ≤ rhoBar C j := by
  unfold rhoBarLo
  split_ifs with hj
  · exact le_rfl
  · refine max_le (rhoBar_nonneg C j) ?_
    have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
    have hu2 : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (C : ℝ) := by
      rw [le_div_iff₀ hC_pos]
      have : (2 * C : ℕ) ≤ j + 1 := by omega
      exact_mod_cast this
    have hlow := dickmanRho_lower_on_two_three hu2
    have hlog : (1 - Real.log 2) - Real.log ((((j + 1 : ℕ) : ℝ) / (C : ℝ)) / 2) =
        1 - Real.log (((j + 1 : ℕ) : ℝ) / (C : ℝ)) := by
      have hu_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / (C : ℝ) := by linarith
      rw [Real.log_div hu_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [hlog] at hlow
    have hcell := trialCellWeight_ge_mul_right (c := (C : ℝ) * (trialMesh : ℝ))
      (mul_pos hC_pos trialMesh_pos) j
    have harg : (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)) / ((C : ℝ) * (trialMesh : ℝ)) =
        ((j + 1 : ℕ) : ℝ) / (C : ℝ) := by
      field_simp [trialMesh_pos.ne']
    rw [harg, trialCellWeight_eq_mesh_mul_rhoBar] at hcell
    have hrho : dickmanRho (((j + 1 : ℕ) : ℝ) / (C : ℝ)) ≤ rhoBar C j :=
      le_of_mul_le_mul_left hcell trialMesh_pos
    exact hlow.trans hrho

lemma rhoBarLo_antitone {C : ℕ} (hC : 0 < C) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    rhoBarLo C j₂ ≤ rhoBarLo C j₁ := by
  unfold rhoBarLo
  split_ifs with h2 h1 h1
  · exact rhoBar_antitone hC hj
  · omega
  · have hstep : max 0 (1 - Real.log (((j₂ + 1 : ℕ) : ℝ) / (C : ℝ))) ≤ rhoBar C j₂ := by
      have := rhoBarLo_le_rhoBar hC j₂
      unfold rhoBarLo at this
      simp only [h2, ↓reduceIte] at this
      exact this
    exact hstep.trans (rhoBar_antitone hC hj)
  · have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
    refine max_le_max_left 0 ?_
    have hlog : Real.log (((j₁ + 1 : ℕ) : ℝ) / (C : ℝ)) ≤ Real.log (((j₂ + 1 : ℕ) : ℝ) / (C : ℝ)) := by
      apply Real.log_le_log (by positivity)
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hj 1) hC_pos.le
    linarith only [hlog]

/-- Normalized weight using `rhoBarLo` (analytic on `[2*C, ∞)`). -/
noncomputable def normWeightLo (C j : ℕ) : ℝ :=
  (trialMesh : ℝ) * rhoBarLo C j * (trialProfileValue j : ℝ) ^ 2 / (cNorm : ℝ)

lemma normWeightLo_nonneg (C j : ℕ) : 0 ≤ normWeightLo C j := by
  unfold normWeightLo
  have h1 : 0 ≤ (trialMesh : ℝ) := trialMesh_pos.le
  have h2 : 0 ≤ rhoBarLo C j := rhoBarLo_nonneg C j
  have h3 : 0 ≤ (trialProfileValue j : ℝ) ^ 2 := sq_nonneg _
  exact div_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) cNorm_pos.le

lemma normWeightLo_le {C : ℕ} (hC : 0 < C) (j : ℕ) :
    normWeightLo C j ≤ normWeight C j := by
  unfold normWeightLo normWeight
  refine div_le_div_of_nonneg_right ?_ cNorm_pos.le
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (rhoBarLo_le_rhoBar hC j) trialMesh_pos.le

lemma normWeightLo_antitone {C : ℕ} (hC : 0 < C) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    normWeightLo C j₂ ≤ normWeightLo C j₁ := by
  unfold normWeightLo
  refine div_le_div_of_nonneg_right ?_ cNorm_pos.le
  have hrho : rhoBarLo C j₂ ≤ rhoBarLo C j₁ := rhoBarLo_antitone hC hj
  have hprof : (trialProfileValue j₂ : ℝ) ^ 2 ≤ (trialProfileValue j₁ : ℝ) ^ 2 := by
    have ht1 : 0 ≤ (trialCellMidpoint j₁ : ℝ) := by
      have hh := trialMesh_pos.le
      unfold trialCellMidpoint; push_cast; positivity
    have hle : (trialCellMidpoint j₁ : ℝ) ≤ (trialCellMidpoint j₂ : ℝ) := by
      unfold trialCellMidpoint
      have hcast : ((j₁ : ℝ) + 1 / 2) ≤ ((j₂ : ℝ) + 1 / 2) := by
        have : (j₁ : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr hj
        linarith
      push_cast
      exact mul_le_mul_of_nonneg_right hcast trialMesh_pos.le
    have hp1 : (trialProfileValue j₁ : ℝ) = trialProfile (trialCellMidpoint j₁ : ℝ) := by
      unfold trialProfileValue trialProfile; push_cast; rfl
    have hp2 : (trialProfileValue j₂ : ℝ) = trialProfile (trialCellMidpoint j₂ : ℝ) := by
      unfold trialProfileValue trialProfile; push_cast; rfl
    rw [hp1, hp2]
    have hanti := trialProfile_antitone ht1 hle
    have hnn2 := trialProfile_nonneg (ht1.trans hle)
    nlinarith only [hanti, hnn2]
  have h1 : (trialMesh : ℝ) * rhoBarLo C j₂ ≤ (trialMesh : ℝ) * rhoBarLo C j₁ :=
    mul_le_mul_of_nonneg_left hrho trialMesh_pos.le
  exact mul_le_mul h1 hprof (sq_nonneg _) (mul_nonneg trialMesh_pos.le (rhoBarLo_nonneg C j₁))

/-- Lower bound on `trialJLambdaH` replacing `normWeight` by `normWeightLo` on caps `35419` and `35265`. -/
theorem trialJLambdaH_ge_seven_caps_lo :
    (40 / ((cNorm : ℝ) * (10000000000 : ℝ) ^ 2)) *
      ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 *
      (jCapSum 98264 (normWeight 68225) jWeight68225 +
       jCapSum 98264 (normWeight 49152) jWeight49152 +
       jCapSum 98264 (normWeight 46580) jWeight46580 +
       jCapSum 87250 (normWeight 44976) jWeight44976 +
       jCapSum 89915 (normWeightLo 35419) jWeight35419 +
       jCapSum 87195 (normWeight 44781) jWeight44781 +
       jCapSum 89525 (normWeightLo 35265) jWeight35265) ≤
    PrimeGap186.trialJLambdaH := by
  rw [trialJLambdaH_eq_seven_caps]
  have hfac_nn : 0 ≤ (40 / ((cNorm : ℝ) * (10000000000 : ℝ) ^ 2)) *
      ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 := by
    have hc : (0 : ℝ) < (cNorm : ℝ) := cNorm_pos
    have hnf : (0 : ℝ) ≤ ((cNorm : ℝ) / ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ))) ^ 40 :=
      (by norm_num : (0 : ℝ) ≤ (212181325411832 / 212181325411850 : ℝ) ^ 40).trans normFactor_bounds.1
    exact mul_nonneg (by positivity) hnf
  refine mul_le_mul_of_nonneg_left ?_ hfac_nn
  have h5 : jCapSum 89915 (normWeightLo 35419) jWeight35419 ≤
      jCapSum 89915 (normWeight 35419) jWeight35419 :=
    jCapSum_mono_weight (normWeightLo_nonneg 35419) (normWeightLo_le (by omega))
      (fun r => if 87250 ≤ r ∧ r < 89915 then jC1 else 0)
      (fun r => by split_ifs <;> first | (unfold jC1; norm_num) | norm_num) trialKernel012
  have h7 : jCapSum 89525 (normWeightLo 35265) jWeight35265 ≤
      jCapSum 89525 (normWeight 35265) jWeight35265 :=
    jCapSum_mono_weight (normWeightLo_nonneg 35265) (normWeightLo_le (by omega))
      (fun r => if 87195 ≤ r ∧ r < 89525 then jC0 else 0)
      (fun r => by split_ifs <;> first | (unfold jC0; norm_num) | norm_num) trialKernel012
  linarith only [h5, h7]

end TrialJReduction

end PrimeGap186
