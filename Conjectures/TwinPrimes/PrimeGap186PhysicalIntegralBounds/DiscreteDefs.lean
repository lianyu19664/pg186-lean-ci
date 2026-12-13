import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.DickmanDensity

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set

namespace PrimeGap186

lemma trialMesh_pos : (0 : ℝ) < (trialMesh : ℝ) := by
  unfold trialMesh
  norm_num

/-- Dickman cell weight for cap `c` on cell `j`: integral of `dickmanRho (t / c)` over
`[j * h, (j + 1) * h)`. -/
noncomputable def trialCellWeight (c : ℝ) (j : ℕ) : ℝ :=
  ∫ t in Set.Ico ((j : ℝ) * (trialMesh : ℝ)) (((j + 1 : ℕ) : ℝ) * (trialMesh : ℝ)),
    dickmanRho (t / c)

lemma trialCellWeight_nonneg (c : ℝ) (j : ℕ) : 0 ≤ trialCellWeight c j := by
  unfold trialCellWeight
  exact setIntegral_nonneg measurableSet_Ico (fun t _ => dickmanRho_nonneg _)

section DiscreteConvolution

/-- 1D discrete convolution of two sequences on `ℕ`. -/
def discreteConv (f g : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), f k * g (r - k)

/-- `n`-fold discrete convolution of `f : ℕ → ℝ`. -/
def discreteConvPow (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun r => if r = 0 then 1 else 0
  | n + 1 => discreteConv f (discreteConvPow f n)

/-- Iterated discrete convolution of a `Fin d`-indexed family of sequences. -/
def multiConv : ∀ {d : ℕ}, (Fin d → ℕ → ℝ) → ℕ → ℝ
  | 0, _, r => if r = 0 then 1 else 0
  | _ + 1, a, r => discreteConv (a 0) (multiConv (fun i => a i.succ)) r

lemma multiConv_const (d : ℕ) (f : ℕ → ℝ) (r : ℕ) :
    multiConv (fun _ : Fin d => f) r = discreteConvPow f d r := by
  induction d generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [multiConv, discreteConvPow, discreteConv]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [ih]

lemma sum_prod_eq_multiConv {d : ℕ} (a : Fin d → ℕ → ℝ) (r : ℕ) :
    (∑ j : Fin d → Fin (r + 1),
      if (∑ i : Fin d, (j i).val) = r then ∏ i : Fin d, a i (j i).val else 0) =
    multiConv a r := by
  induction d generalizing r with
  | zero =>
    simp only [multiConv, Finset.univ_unique, Finset.sum_singleton]
    by_cases hr : 0 = r
    · subst hr; simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, ↓reduceIte]
    · have hr' : r ≠ 0 := Ne.symm hr
      simp only [Finset.univ_eq_empty, Finset.sum_empty, hr, hr', ↓reduceIte]
  | succ n ih =>
    let e : (Fin (n + 1) → Fin (r + 1)) ≃ Fin (r + 1) × (Fin n → Fin (r + 1)) :=
      { toFun := fun j => (j 0, fun i => j i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun j => by
          ext i
          refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨x, y⟩ => by
          ext <;> rfl }
    rw [Fintype.sum_equiv e _ (fun p =>
      if p.1.val + ∑ i : Fin n, (p.2 i).val = r then
        a 0 p.1.val * ∏ i : Fin n, a i.succ (p.2 i).val
      else 0) (fun j => by
        simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.prod_univ_succ])]
    rw [Fintype.sum_prod_type]
    simp only [multiConv, discreteConv]
    rw [← Fin.sum_univ_eq_sum_range (fun k => a 0 k * multiConv (fun i => a i.succ) (r - k)) (r + 1)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← ih (fun i => a i.succ) (r - k.val), Finset.mul_sum]
    have hrestrict :
        (∑ y : Fin n → Fin (r + 1),
          if k.val + ∑ i : Fin n, (y i).val = r then
            a 0 k.val * ∏ i : Fin n, a i.succ (y i).val
          else 0) =
        ∑ y : Fin n → Fin (r - k.val + 1),
          a 0 k.val *
            (if (∑ i : Fin n, (y i).val) = r - k.val then
              ∏ i : Fin n, a i.succ (y i).val
            else 0) := by
      let emb : (Fin n → Fin (r - k.val + 1)) ↪ (Fin n → Fin (r + 1)) :=
        { toFun := fun y i => ⟨(y i).val, by have := (y i).isLt; omega⟩
          inj' := fun y₁ y₂ h => by
            ext i
            simpa using congrArg Fin.val (congr_fun h i) }
      symm
      refine Finset.sum_of_injOn emb (fun _ _ _ _ h => emb.injective h)
        (fun _ _ => Finset.mem_univ _) (fun y _ hnot => ?_) (fun y _ => ?_)
      · simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, not_exists] at hnot
        have hne : k.val + ∑ i : Fin n, (y i).val ≠ r := by
          intro heq
          apply hnot (fun i => ⟨(y i).val, by
            have hle : (y i).val ≤ ∑ j : Fin n, (y j).val :=
              Finset.single_le_sum (f := fun j => (y j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega⟩)
          ext i; rfl
        simp only [hne, ↓reduceIte]
      · have hiff : (∑ i : Fin n, (y i).val) = r - k.val ↔
            k.val + ∑ i : Fin n, (emb y i).val = r := by
          have hk : k.val ≤ r := Nat.lt_succ_iff.mp k.isLt
          have hval : (∑ i : Fin n, (emb y i).val) = ∑ i : Fin n, (y i).val := rfl
          rw [hval]
          omega
        by_cases h : (∑ i : Fin n, (y i).val) = r - k.val
        · simp only [h, hiff.mp h, ↓reduceIte]
          rfl
        · simp only [h, mt hiff.mpr h, ↓reduceIte, mul_zero]
    exact hrestrict

/-- Iterated 1D discrete convolution with marked coordinate powers `blocks`. -/
def blockConv (d : ℕ) (f : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [], r => discreteConvPow f d r
  | e :: rest, r =>
      if d = 0 then 0
      else discreteConv (fun j => f j * (trialCellMidpoint j : ℝ) ^ e)
        (blockConv (d - 1) f rest) r

end DiscreteConvolution

end PrimeGap186
