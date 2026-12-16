import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2MomCert
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.SourceBoundsInner2Kind1Bins

open scoped BigOperators ENNReal NNReal
open Real Complex MeasureTheory Set

namespace PrimeGap186

section EvalShellGenSound

/-- Contiguous partition predicate for a list of `ShellMomBlk2`s covering `[lo, hi)`. -/
def shellBlksCover (lo hi : ℕ) : List ShellMomBlk2 → Prop
  | [] => lo = hi
  | blk :: rest => blk.a = lo ∧ lo ≤ blk.b ∧ shellBlksCover blk.b hi rest

lemma shellBlksCover_le {lo hi : ℕ} {blks : List ShellMomBlk2} (h : shellBlksCover lo hi blks) :
    lo ≤ hi := by
  induction blks generalizing lo with
  | nil => exact le_of_eq h
  | cons blk rest ih =>
      rcases h with ⟨_, hle, hrest⟩
      exact hle.trans (ih hrest)

/-- Soundness of `evalShellGen2` across any contiguous partition `blks` of `[0, 87234)`. -/
theorem mem_evalShellGen2 (blks : List ShellMomBlk2) {K_oct m Nt : ℕ}
    (hK : 0 < K_oct) {sigNum sigDen : ℤ} (hden : 0 < sigDen)
    (hcov : shellBlksCover 0 87234 blks)
    {f : ℕ → ℝ}
    (hblks : ∀ blk ∈ blks,
      0 < blk.W ∧ blk.b ≤ 87234 ∧
      (∀ j ∈ Finset.Ico blk.a blk.b, |(j : ℝ) - (blk.jc : ℝ)| ≤ (blk.W : ℝ)) ∧
      Nt + 12 ≤ blk.moms.length ∧
      (∀ q (hq : q < blk.moms.length),
        (blk.moms[q]'hq).mem (∑ j ∈ Finset.Ico blk.a blk.b,
          f j * (((j : ℝ) - (blk.jc : ℝ)) / (blk.W : ℝ)) ^ q)) ∧
      ∑ j ∈ Finset.Ico blk.a blk.b, |f j| ≤ (blk.l1Hi : ℝ) / (iScale2 : ℝ)) :
    (evalShellGen2 blks K_oct m Nt sigNum sigDen).length = 13 ∧
    ∀ e (he : e < 13),
      ((evalShellGen2 blks K_oct m Nt sigNum sigDen)[e]'(by
        have hlen : (evalShellGen2 blks K_oct m Nt sigNum sigDen).length = 13 := by
          unfold evalShellGen2
          have : ∀ (ls : List ShellMomBlk2) (init : List CBox2), init.length = 13 →
              (ls.foldl (fun acc blk =>
                let cur := evalShellBlockGen2 blk K_oct m Nt sigNum sigDen
                (List.range 13).map fun e =>
                  (acc.getD e (CBox2.ofIBox (IBox2.ofInt 0))).add
                    (cur.getD e (CBox2.ofIBox (IBox2.ofInt 0)))) init).length = 13 := by
            intro ls; induction ls with
            | nil => intro init hi; exact hi
            | cons b r ih => intro init _; exact ih _ (by simp)
          exact this blks _ (by simp)
        omega)).mem
        (genPoly 87234 (fun j => f j * (trialCellMidpoint j : ℝ) ^ e)
          (Complex.exp (-(((sigNum : ℝ) / (sigDen : ℝ) : ℝ) : ℂ)) *
            rootOfUnity (8 * K_oct) ^ m)) := by
  set z : ℂ := Complex.exp (-(((sigNum : ℝ) / (sigDen : ℝ) : ℝ) : ℂ)) *
    rootOfUnity (8 * K_oct) ^ m
  set step : List CBox2 → ShellMomBlk2 → List CBox2 := fun acc blk =>
    let cur := evalShellBlockGen2 blk K_oct m Nt sigNum sigDen
    (List.range 13).map fun e =>
      (acc.getD e (CBox2.ofIBox (IBox2.ofInt 0))).add
        (cur.getD e (CBox2.ofIBox (IBox2.ofInt 0)))
  have hfold : ∀ (ls : List ShellMomBlk2) (lo : ℕ) (init : List CBox2),
      shellBlksCover lo 87234 ls →
      ∀ (hlen0 : init.length = 13),
      (∀ e (he : e < 13), (init[e]'(by omega)).mem
        (∑ j ∈ Finset.Ico 0 lo, ((f j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * z ^ j)) →
      (∀ blk ∈ ls,
        0 < blk.W ∧ blk.b ≤ 87234 ∧
        (∀ j ∈ Finset.Ico blk.a blk.b, |(j : ℝ) - (blk.jc : ℝ)| ≤ (blk.W : ℝ)) ∧
        Nt + 12 ≤ blk.moms.length ∧
        (∀ q (hq : q < blk.moms.length),
          (blk.moms[q]'hq).mem (∑ j ∈ Finset.Ico blk.a blk.b,
            f j * (((j : ℝ) - (blk.jc : ℝ)) / (blk.W : ℝ)) ^ q)) ∧
        ∑ j ∈ Finset.Ico blk.a blk.b, |f j| ≤ (blk.l1Hi : ℝ) / (iScale2 : ℝ)) →
      (ls.foldl step init).length = 13 ∧
      ∀ e (he : e < 13), ((ls.foldl step init)[e]'(by
        have hlen : ∀ (xs : List ShellMomBlk2) (a0 : List CBox2), a0.length = 13 →
            (xs.foldl step a0).length = 13 := by
          intro xs; induction xs with
          | nil => intro a0 h; exact h
          | cons _ _ ih => intro a0 _; exact ih _ (by simp [step])
        rw [hlen ls init hlen0]; exact he)).mem
        (∑ j ∈ Finset.Ico 0 87234, ((f j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * z ^ j) := by
    intro ls
    induction ls with
    | nil =>
        intro lo init hcov' hlen hinit _
        subst hcov'
        exact ⟨hlen, hinit⟩
    | cons blk rest ih =>
        intro lo init hcov' hlen hinit hblks'
        rcases hcov' with ⟨ha_eq, hlo_b, hrest_cov⟩
        rcases hblks' blk (List.mem_cons_self ..) with ⟨hW, hb_lt, hdist, hmlen, hmoms, hl1⟩
        have hblk := mem_evalShellBlockGen2 blk (m := m) (sigNum := sigNum) hK hW hb_lt hdist hden hmlen hmoms hl1
        apply ih blk.b (step init blk) hrest_cov (by simp [step])
        · intro e he
          simp only [step, List.getElem_map, List.getElem_range]
          have hget1 : init.getD e (CBox2.ofIBox (IBox2.ofInt 0)) = init[e]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          have hget2 : (evalShellBlockGen2 blk K_oct m Nt sigNum sigDen).getD e
              (CBox2.ofIBox (IBox2.ofInt 0)) =
              (evalShellBlockGen2 blk K_oct m Nt sigNum sigDen)[e]'(by rw [hblk.1]; exact he) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hblk.1]; exact he)]; rfl
          rw [hget1, hget2]
          have hsum_split : ∑ j ∈ Finset.Ico 0 blk.b,
                ((f j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * z ^ j =
              (∑ j ∈ Finset.Ico 0 lo, ((f j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * z ^ j) +
              (∑ j ∈ Finset.Ico blk.a blk.b, ((f j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * z ^ j) := by
            rw [ha_eq, ← Finset.sum_Ico_consecutive _ (Nat.zero_le lo) hlo_b]
          rw [hsum_split]
          exact CBox2.mem_add (hinit e he) (hblk.2 e he)
        · exact fun b hb => hblks' b (List.mem_cons_of_mem blk hb)
  have h0 := hfold blks 0 (List.replicate 13 (CBox2.ofIBox (IBox2.ofInt 0))) hcov (by simp)
    (fun e he => by
      simp only [List.getElem_replicate, Finset.Ico_self, Finset.sum_empty]
      exact ⟨by simpa [CBox2.ofIBox] using IBox2.mem_ofInt 0, by simpa [CBox2.ofIBox] using IBox2.mem_ofInt 0⟩) hblks
  refine ⟨h0.1, fun e he => ?_⟩
  have hgen : genPoly 87234 (fun j => f j * (trialCellMidpoint j : ℝ) ^ e) z =
      ∑ j ∈ Finset.Ico 0 87234, ((f j * (trialCellMidpoint j : ℝ) ^ e : ℝ) : ℂ) * z ^ j := by
    unfold genPoly
    rw [Nat.Ico_zero_eq_range]
  rw [hgen]
  exact h0.2 e he

end EvalShellGenSound

section ScaledRowCertifiers

private lemma innerMass_oneMarked_truncSeq_eq (f0 f1 : ℕ → ℝ) {r : ℕ} (hr : r < 87234) :
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (trialKernel012 s₁ r / (10000000000 : ℝ)) *
      (trialKernel012 s₂ r / (10000000000 : ℝ)) *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * oneMarkedBlockConv 39 (truncSeq 87234 f0) (truncSeq 87234 f1) p.2 r)).sum =
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (trialKernel012 s₁ r / (10000000000 : ℝ)) *
      (trialKernel012 s₂ r / (10000000000 : ℝ)) *
        ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
          p.1 * oneMarkedBlockConv 39 f0 f1 p.2 r)).sum := by
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => congrArg _ ?_))
  rw [← oneMarkedBlockMoment_eq_sum_oneMarkedBlockConv, ← oneMarkedBlockMoment_eq_sum_oneMarkedBlockConv]
  refine Finset.sum_congr rfl (fun idx _ => ?_)
  split_ifs with hsum
  · exact congrArg (· * _) (Finset.sum_congr rfl (fun k _ => Finset.prod_congr rfl (fun l _ => by
      have hlt : (idx l).val < 87234 := Nat.lt_of_lt_of_le (idx l).isLt (Nat.succ_le_of_lt hr)
      split_ifs <;> simp [truncSeq, hlt])))
  · rfl


/-- Scaled `kind = 0` row certifier (`j ∈ {0..4}`) using `inner2_quad_dft_of_blocks_scaled`
with `(E_G, E_P)` power-of-10 scaling. -/
theorem certify_inner2_kind0_row_scaled (j target K_oct K_freq Nt E_G E_P : ℕ)
    (hk0 : physicalSourceComponentKind 2 j = 0)
    (ha : 0 < ((physicalSourceComponentEndpoints 2 j).1 : ℝ))
    (hab : ((physicalSourceComponentEndpoints 2 j).1 : ℝ) ≤
      ((physicalSourceComponentEndpoints 2 j).2 : ℝ))
    (hb_cap : ((physicalSourceComponentEndpoints 2 j).2 : ℝ) ≤ (35265 : ℝ) * (trialMesh : ℝ))
    (hord : ((physicalSourceGroup 2).order : ℝ) = 2)
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct)
    (h87233_M : 87233 < 8 * K_oct) (hNt : 1 ≤ Nt)
    (σ : ℝ) {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (hσ_rad : σ + (physicalSourceTheta 2 j : ℝ) * (trialMesh : ℝ) =
      (sigRadNum : ℝ) / (sigRadDen : ℝ))
    {prefBox : IBox2}
    (hpref : prefBox.mem ((10 : ℝ) ^ E_P *
      (Real.exp ((physicalSourceTheta 2 j : ℝ) *
        (((physicalSourceComponentEndpoints 2 j).2 : ℝ) - ((physicalSourceGroup 2).threshold : ℝ))) /
        (cNorm : ℝ))))
    {freqG : List (ℕ × List (List CBox2))}
    (hfreq_ms : freqG.map Prod.fst = List.range K_freq)
    (hG : ∀ entry ∈ freqG, ∀ s₁ s₂ : Fin 11,
      (cmatGet2 entry.2 s₁ s₂).mem
        (genPoly (39 * 87234 + 1) (fun r => (10 : ℝ) ^ E_G *
          ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            p.1 * oneMarkedBlockConv 39
              (truncSeq 87234 (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ)))
              (truncSeq 87234 (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
                ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ)))
              p.2 r)).sum)
          (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ entry.1)))
    {blkHi : List ℤ} (hblkHi_len : blkHi.length = 13)
    (hblks : ∀ i (hi : i < 13),
      (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) K_oct Nt
        sigRadNum sigRadDen freqG).hi ≤ blkHi[i]'(by omega))
    {hiScaled : ℤ}
    (hhi : 2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((((10 : ℝ) ^ E_P * (Real.exp ((physicalSourceTheta 2 j : ℝ) *
                (((physicalSourceComponentEndpoints 2 j).2 : ℝ) - ((physicalSourceGroup 2).threshold : ℝ))) /
                (cNorm : ℝ))) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly (39 * 87234 + 1) (fun r => (10 : ℝ) ^ E_G *
            ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              p.1 * oneMarkedBlockConv 39
                (truncSeq 87234 (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ)))
                (truncSeq 87234 (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
                  ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ)))
                p.2 r)).sum)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            ((((10 : ℝ) ^ E_P * (Real.exp ((physicalSourceTheta 2 j : ℝ) *
                (((physicalSourceComponentEndpoints 2 j).2 : ℝ) - ((physicalSourceGroup 2).threshold : ℝ))) /
                (cNorm : ℝ))) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly (39 * 87234 + 1) (fun r => (10 : ℝ) ^ E_G *
            ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              p.1 * oneMarkedBlockConv 39
                (truncSeq 87234 (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ)))
                (truncSeq 87234 (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
                  ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ)))
                p.2 r)).sum)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ))
    (hfinal :
      let loBox := prefBox.mulFast ⟨0, max 0 blkHi.sum⟩
      (loBox.hi + hiScaled) * 40 * (10 : ℤ) ^ 22 ≤
        (target : ℤ) * 23685317815 * (8 * (K_oct : ℤ)) * (10 : ℤ) ^ (E_G + E_P)) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 j Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (sourceTargetBound target) := by
  have hstep := inner2_kind0_lintegral_le_scaled_quad_sum j hk0 ha hab hb_cap hord
  dsimp only at hstep
  refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
  have hR_eq : ∀ r ∈ Finset.Icc (84931 : ℕ) 87233,
      inner2Kind0RadWt ((physicalSourceComponentEndpoints 2 j).2 : ℝ)
          ((physicalSourceGroup 2).threshold : ℝ) (physicalSourceTheta 2 j : ℝ) r *
        Real.exp (σ * (r : ℝ)) =
        (Real.exp ((physicalSourceTheta 2 j : ℝ) *
          (((physicalSourceComponentEndpoints 2 j).2 : ℝ) - ((physicalSourceGroup 2).threshold : ℝ))) /
          (cNorm : ℝ)) *
          Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) := by
    intro r _
    unfold inner2Kind0RadWt
    rw [div_mul_eq_mul_div, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    rw [← hσ_rad]; ring
  have hnn0 : ∀ k, 0 ≤ truncSeq 87234 (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
      (physicalSourceTheta 2 j : ℝ)) k := fun k => by
    unfold truncSeq; split_ifs
    · exact div_nonneg (mul_nonneg (kind0ScaledWeight0_nonneg _ _ _ _) (sq_nonneg _)) cNorm_pos.le
    · exact le_rfl
  have hnn1 : ∀ k, 0 ≤ truncSeq 87234 (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
      ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ)) k := fun k => by
    unfold truncSeq; split_ifs
    · exact div_nonneg (mul_nonneg (kind0ScaledWeight1_nonneg _ _ _ _ _) (sq_nonneg _)) cNorm_pos.le
    · exact le_rfl
  have hPSD : ∀ r ∈ Finset.Icc (84931 : ℕ) 87233, ∀ n < 39 * 87234 + 1,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) *
        (trialKernel012 s₂ r / (10000000000 : ℝ)) *
          ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
            p.1 * oneMarkedBlockConv 39
              (truncSeq 87234 (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ)))
              (truncSeq 87234 (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
                ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ)))
              p.2 n)).sum :=
    fun r _ n _ => oneMarked_quad_psd 39 (fun s => trialKernel012 s r / (10000000000 : ℝ))
      (truncSeq 87234 (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ)))
      (truncSeq 87234 (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
        ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ))) hnn0 hnn1 n
  have hdft := inner2_quad_dft_of_blocks_scaled (K_oct := K_oct) (K_freq := K_freq) (Nt := Nt)
    (D := 39 * 87234 + 1) (target := target) (E_G := E_G) (E_P := E_P) hK_oct hK1 hKH h87233_M (by omega) hNt
    σ (inner2Kind0RadWt ((physicalSourceComponentEndpoints 2 j).2 : ℝ)
        ((physicalSourceGroup 2).threshold : ℝ) (physicalSourceTheta 2 j : ℝ))
    (fun r _ => inner2Kind0RadWt_nonneg _ _ _ r)
    hden hsig_nn (div_nonneg (Real.exp_nonneg _) cNorm_pos.le) hpref hR_eq
    (fun s₁ s₂ n => ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
      p.1 * oneMarkedBlockConv 39
        (truncSeq 87234 (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ)))
        (truncSeq 87234 (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
          ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ)))
        p.2 n)).sum)
    hPSD hfreq_ms hG hblkHi_len hblks hhi hfinal
  have hdft' : ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
        inner2Kind0RadWt ((physicalSourceComponentEndpoints 2 j).2 : ℝ)
          ((physicalSourceGroup 2).threshold : ℝ) (physicalSourceTheta 2 j : ℝ) r *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) *
            ((expandSignature 39 (trialAngularList s₁ ++ trialAngularList s₂)).map (fun p =>
              p.1 * oneMarkedBlockConv 39
                (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ))
                (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
                  ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ))
                p.2 r)).sum ≤
      ((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun r hr => ?_))) hdft
    exact congrArg _ (innerMass_oneMarked_truncSeq_eq
      (inner2NormW0 ((physicalSourceComponentEndpoints 2 j).1 : ℝ) (physicalSourceTheta 2 j : ℝ))
      (inner2NormW1 ((physicalSourceComponentEndpoints 2 j).1 : ℝ)
        ((physicalSourceComponentEndpoints 2 j).2 : ℝ) (physicalSourceTheta 2 j : ℝ))
      (by have := (Finset.mem_Icc.mp hr).2; omega)).symm
  have hmul := mul_le_mul_of_nonneg_left hdft' (pow_nonneg cNorm_pos.le 40)
  have htgt_eq : (cNorm : ℝ) ^ 40 * (((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42)) =
      sourceTargetBound target := by
    unfold sourceTargetBound; ring
  rwa [htgt_eq] at hmul

/-- Scaled `kind = 1` cell-level row certifier (`j = 5`) using `inner2_quad_dft_of_blocks_scaled`
with `E_G` power-of-10 scaling (`E_P = 0`). -/
theorem certify_inner2_kind1_cell_row_scaled (target K_oct K_freq Nt N_bins E_G : ℕ)
    (t : ℕ → ℝ) (ht_mono : ∀ m, t m ≤ t (m + 1))
    (ht0 : t 0 = ((physicalSourceComponentEndpoints 2 5).1 : ℝ))
    (htN : t N_bins = ((physicalSourceComponentEndpoints 2 5).2 : ℝ))
    (hk1 : physicalSourceComponentKind 2 5 = 1)
    (hq_lo : 0 < t 0) (hq_cap : t N_bins ≤ (trialLargestCap : ℝ))
    (hmu_pos : 0 < ((physicalSourceGroup 2).order : ℝ))
    (hr_lo_pos : 0 < (((physicalSourceGroup 2).threshold : ℝ) - t N_bins) /
      ((physicalSourceGroup 2).order : ℝ))
    (hr_lt_q : (((physicalSourceGroup 2).threshold : ℝ) - t 0) /
      ((physicalSourceGroup 2).order : ℝ) < t 0)
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct)
    (h87233_M : 87233 < 8 * K_oct) (hNt : 1 ≤ Nt)
    (σ : ℝ) {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (hσ_eq : σ = (sigRadNum : ℝ) / (sigRadDen : ℝ))
    {prefBox : IBox2} (hpref : prefBox.mem (1 / (cNorm : ℝ)))
    (S : Fin 11 → Fin 11 → ℕ → ℝ)
    (hS_bound : (∑ m ∈ Finset.range N_bins,
      (3 * (trialMesh : ℝ) / t m) *
        ∑ dq ∈ Finset.Icc ⌊t m / (trialMesh : ℝ)⌋₊ (⌊t (m + 1) / (trialMesh : ℝ)⌋₊ + 1),
          ∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            if dq ≤ r then
              ∑ idx : Fin 39 → Fin (r - dq + 1),
                if (∑ l : Fin 39, (idx l).val) = r - dq then
                  ∑ k : Fin 39,
                    outerShellPrefix 2 (fun l => if l = k then (idx l).val + dq else (idx l).val) ^ 2 *
                    ∑ i : Fin 39,
                      ∏ l : Fin 39,
                        if l = i then
                          (trialCellWeight (t (m + 1)) (idx l).val -
                            trialCellWeight ((((physicalSourceGroup 2).threshold : ℝ) - t (m + 1)) /
                              ((physicalSourceGroup 2).order : ℝ)) (idx l).val)
                        else trialCellWeight (t (m + 1)) (idx l).val
                else 0
            else 0) ≤
      (cNorm : ℝ) ^ 40 * ∑ r ∈ Finset.Icc (84931 : ℕ) 87233, (1 / (cNorm : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r)
    (hPSD : ∀ r ∈ Finset.Icc (84931 : ℕ) 87233, ∀ n < 39 * 87234 + 1,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) *
        (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ n)
    {freqG : List (ℕ × List (List CBox2))}
    (hfreq_ms : freqG.map Prod.fst = List.range K_freq)
    (hG : ∀ entry ∈ freqG, ∀ s₁ s₂ : Fin 11,
      (cmatGet2 entry.2 s₁ s₂).mem
        (genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G * S s₁ s₂ n)
          (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ entry.1)))
    {blkHi : List ℤ} (hblkHi_len : blkHi.length = 13)
    (hblks : ∀ i (hi : i < 13),
      (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) K_oct Nt
        sigRadNum sigRadDen freqG).hi ≤ blkHi[i]'(by omega))
    {hiScaled : ℤ}
    (hhi : 2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((1 / (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G * S s₁ s₂ n)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((1 / (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G * S s₁ s₂ n)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ))
    (hfinal :
      let loBox := prefBox.mulFast ⟨0, max 0 blkHi.sum⟩
      (loBox.hi + hiScaled) * 40 * (10 : ℤ) ^ 22 ≤
        (target : ℤ) * 23685317815 * (8 * (K_oct : ℤ)) * (10 : ℤ) ^ E_G) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 5 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (sourceTargetBound target) := by
  have hlint_sum := inner2_kind1_cell_lintegral_le_bins N_bins t ht_mono ht0 htN hk1 hq_lo hq_cap
    hmu_pos hr_lo_pos hr_lt_q
  refine hlint_sum.trans (ENNReal.ofReal_le_ofReal (hS_bound.trans ?_))
  have hdft := inner2_quad_dft_of_blocks_scaled (K_oct := K_oct) (K_freq := K_freq) (Nt := Nt)
    (D := 39 * 87234 + 1) (target := target) (E_G := E_G) (E_P := 0) hK_oct hK1 hKH h87233_M (by omega) hNt
    σ (fun _ => 1 / (cNorm : ℝ)) (fun _ _ => div_nonneg zero_le_one cNorm_pos.le)
    hden hsig_nn (div_nonneg zero_le_one cNorm_pos.le) (by simpa using hpref)
    (fun r _ => by rw [hσ_eq]) S hPSD hfreq_ms hG hblkHi_len hblks
    (by simpa using hhi) (by simpa using hfinal)
  have hmul := mul_le_mul_of_nonneg_left hdft (pow_nonneg cNorm_pos.le 40)
  have htgt_eq : (cNorm : ℝ) ^ 40 * (((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42)) =
      sourceTargetBound target := by
    unfold sourceTargetBound; ring
  rwa [htgt_eq] at hmul

/-- Scaled `kind = 2` row certifier (`j = 6`) using `inner2_quad_dft_of_blocks_scaled`
with `E_G` power-of-10 scaling (`E_P = 0`). -/
theorem certify_inner2_kind2_row_scaled (target K_oct K_freq Nt E_G : ℕ)
    (hk2 : physicalSourceComponentKind 2 6 = 2)
    (ha : 0 < ((physicalSourceGroup 2).split : ℝ))
    (ha_cap : ((physicalSourceGroup 2).split : ℝ) ≤ (trialLargestCap : ℝ))
    (hac : ((physicalSourceGroup 2).split : ℝ) ≤ (35265 : ℝ) * (trialMesh : ℝ))
    (hK_oct : 0 < K_oct) (hK1 : 1 ≤ K_freq) (hKH : K_freq ≤ 4 * K_oct)
    (h87233_M : 87233 < 8 * K_oct) (hNt : 1 ≤ Nt)
    (σ : ℝ) {sigRadNum sigRadDen : ℤ} (hden : 0 < sigRadDen) (hsig_nn : 0 ≤ sigRadNum)
    (hσ_eq : σ = (sigRadNum : ℝ) / (sigRadDen : ℝ))
    {prefBox : IBox2} (hpref : prefBox.mem (1 / (cNorm : ℝ)))
    (S : Fin 11 → Fin 11 → ℕ → ℝ)
    (hS_bound : (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
      ∑ idx : Fin 39 → Fin (r + 1),
        if (∑ l : Fin 39, (idx l).val) = r then
          outerShellPrefix 2 (fun l => (idx l).val) ^ 2 *
            ∑ v ∈ (Finset.univ : Finset (Fin 39 → Fin 4)).filter (fun v => ∑ l : Fin 39, (v l).val = 3),
              ∏ l : Fin 39,
                kind2Weight (v l).val ((physicalSourceGroup 2).split : ℝ)
                  ((44781 : ℝ) * (trialMesh : ℝ)) (idx l).val
        else 0) ≤
      (cNorm : ℝ) ^ 40 * ∑ r ∈ Finset.Icc (84931 : ℕ) 87233, (1 / (cNorm : ℝ)) *
        ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (trialKernel012 s₁ r / (10000000000 : ℝ)) *
          (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ r)
    (hPSD : ∀ r ∈ Finset.Icc (84931 : ℕ) 87233, ∀ n < 39 * 87234 + 1,
      0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (trialKernel012 s₁ r / (10000000000 : ℝ)) *
        (trialKernel012 s₂ r / (10000000000 : ℝ)) * S s₁ s₂ n)
    {freqG : List (ℕ × List (List CBox2))}
    (hfreq_ms : freqG.map Prod.fst = List.range K_freq)
    (hG : ∀ entry ∈ freqG, ∀ s₁ s₂ : Fin 11,
      (cmatGet2 entry.2 s₁ s₂).mem
        (genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G * S s₁ s₂ n)
          (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ entry.1)))
    {blkHi : List ℤ} (hblkHi_len : blkHi.length = 13)
    (hblks : ∀ i (hi : i < 13),
      (evalInner2RadBlockQuad2 (inner2RBlks.getD i inner2RadBlkDef) K_oct Nt
        sigRadNum sigRadDen freqG).hi ≤ blkHi[i]'(by omega))
    {hiScaled : ℤ}
    (hhi : 2 * ∑ m ∈ Finset.Ico K_freq (4 * K_oct),
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((1 / (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ m) *
          genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G * S s₁ s₂ n)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ m)‖ +
        ‖∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Icc (84931 : ℕ) 87233,
            (((1 / (cNorm : ℝ)) *
              Real.exp (((sigRadNum : ℝ) / (sigRadDen : ℝ)) * (r : ℝ)) *
              (trialKernel012 s₁ r / (10000000000 : ℝ)) *
              (trialKernel012 s₂ r / (10000000000 : ℝ)) : ℝ) : ℂ) *
              (rootOfUnity (8 * K_oct) ^ (-(r : ℤ))) ^ (4 * K_oct)) *
          genPoly (39 * 87234 + 1) (fun n => (10 : ℝ) ^ E_G * S s₁ s₂ n)
            (Complex.exp (-(σ : ℂ)) * rootOfUnity (8 * K_oct) ^ (4 * K_oct))‖ ≤
        (hiScaled : ℝ) / (iScale2 : ℝ))
    (hfinal :
      let loBox := prefBox.mulFast ⟨0, max 0 blkHi.sum⟩
      (loBox.hi + hiScaled) * 40 * (10 : ℤ) ^ 22 ≤
        (target : ℤ) * 23685317815 * (8 * (K_oct : ℤ)) * (10 : ℤ) ^ E_G) :
    ∫⁻ Y : Fin 39 → FiniteMeasure ℝ,
      ENNReal.ofReal (physicalSourceCover 2 6 Y *
        outerShellPrefix 2 (fun k => trialCellIndex (Y k)) ^ 2)
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure) ≤
    ENNReal.ofReal (sourceTargetBound target) := by
  have hstep := inner2_kind2_lintegral_le_const_cap hk2 ha ha_cap hac
  refine hstep.trans (ENNReal.ofReal_le_ofReal (hS_bound.trans ?_))
  have hdft := inner2_quad_dft_of_blocks_scaled (K_oct := K_oct) (K_freq := K_freq) (Nt := Nt)
    (D := 39 * 87234 + 1) (target := target) (E_G := E_G) (E_P := 0) hK_oct hK1 hKH h87233_M (by omega) hNt
    σ (fun _ => 1 / (cNorm : ℝ)) (fun _ _ => div_nonneg zero_le_one cNorm_pos.le)
    hden hsig_nn (div_nonneg zero_le_one cNorm_pos.le) (by simpa using hpref)
    (fun r _ => by rw [hσ_eq]) S hPSD hfreq_ms hG hblkHi_len hblks
    (by simpa using hhi) (by simpa using hfinal)
  have hmul := mul_le_mul_of_nonneg_left hdft (pow_nonneg cNorm_pos.le 40)
  have htgt_eq : (cNorm : ℝ) ^ 40 * (((target : ℝ) * 23685317815) / (40 * (10 : ℝ) ^ 42)) =
      sourceTargetBound target := by
    unfold sourceTargetBound; ring
  rwa [htgt_eq] at hmul

end ScaledRowCertifiers

end PrimeGap186
