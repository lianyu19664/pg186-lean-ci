import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHCertMidP0
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHAnalytic
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialIHTuples

open scoped BigOperators

namespace PrimeGap186

section TrialIHCertMid

/-!
### Section 1: TV-Abel `P_e` Bounds (`e = 1..12`)
-/

def vHiNumList : List ℕ := [6068088491, 126543992, 7282609, 780241, 123061, 25456, 6476, 1943, 670, 260, 113, 54]

def vHiNum (e : ℕ) : ℕ :=
  if 1 ≤ e then vHiNumList.getD (e - 1) 0 else 0

def tvCutsBase : List ℕ :=
  [0, 200, 400, 700, 1100, 1700, 2600, 4000, 6000, 8000, 12000, 16000, 24000, 32000, 48000]

def tvCuts (e : ℕ) : List ℕ :=
  (tvCutsBase.filter (fun c => decide (c < 4000 * e - 1))) ++ [4000 * e - 1]

private def vUbBox (j : ℕ) : IBox2 :=
  let hNum : ℤ := 2742997
  let hDen : ℤ := 2624989 * 98304
  let tNum : ℤ := (2 * (j : ℤ) + 1) * hNum
  let tDen : ℤ := 2 * hDen
  let a1 := IBox2.ofRat (21 * tDen) (200 * tDen + 2 * tNum)
  let a2 := IBox2.ofRat (179 * tDen) (200 * tDen + 36280 * tNum)
  let tp := a1.add a2
  let hc := IBox2.ofRat (hNum * 10000000000000000) (hDen * 212181325411832)
  hc.mulFast (tp.mulFast tp)

private def uBox (e j : ℕ) : IBox2 :=
  let t := IBox2.ofRat ((2 * (j : ℤ) + 1) * 2742997) (2 * 2624989 * 98304)
  (t.pow e).mulFast (IBox2.expSplit2 (-(j : ℤ)) 4000)

private def cutSumTVBox (e : ℕ) : List ℕ → IBox2
  | a :: b :: rest =>
      ((vUbBox a).mulFast ((uBox e b).sub (uBox e a))).add (cutSumTVBox e (b :: rest))
  | _ => IBox2.ofInt 0

private def tvAbelNumBox (e : ℕ) : IBox2 :=
  let t0 := (vUbBox 0).mulFast (uBox e 0)
  let tTail := (cutSumTVBox e (tvCuts e)).add ((vUbBox (4000 * e)).mulFast (uBox e (4000 * e)))
  let s := t0.add tTail
  s.add s

private lemma tvAbelNumBox_check :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ).all (fun e =>
      decide ((tvAbelNumBox e).hi * 1000000000000000 ≤ (vHiNum e : ℤ) * iScale2)) = true := by
  decide

private lemma tvCuts_valid :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ).all (fun e =>
      decide ((tvCuts e).head? = some 0 ∧ (tvCuts e).getLast? = some (4000 * e - 1) ∧
        (tvCuts e).Pairwise (· ≤ ·))) = true := by
  decide

private lemma mem_vUbBox (j : ℕ) :
    (vUbBox j).mem (((trialMesh : ℝ) / (cNorm : ℝ)) * trialProfileValue j ^ 2) := by
  unfold vUbBox
  set hNum : ℤ := 2742997
  set hDen : ℤ := 2624989 * 98304
  set tNum : ℤ := (2 * (j : ℤ) + 1) * hNum
  set tDen : ℤ := 2 * hDen
  have htDen : (0 : ℤ) < tDen := by positivity
  have htNum : (0 : ℤ) ≤ tNum := by positivity
  have h1 : (IBox2.ofRat (21 * tDen) (200 * tDen + 2 * tNum)).mem
      ((21 / 200 : ℝ) / (1 + (trialCellMidpoint j : ℝ) / 100)) := by
    have hm := IBox2.mem_ofRat (21 * tDen) (den := 200 * tDen + 2 * tNum) (by omega)
    convert hm using 1
    unfold trialCellMidpoint trialMesh
    dsimp only [tNum, tDen, hNum, hDen]
    push_cast; field_simp; ring
  have h2 : (IBox2.ofRat (179 * tDen) (200 * tDen + 36280 * tNum)).mem
      ((179 / 200 : ℝ) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint j : ℝ))) := by
    have hm := IBox2.mem_ofRat (179 * tDen) (den := 200 * tDen + 36280 * tNum) (by omega)
    convert hm using 1
    unfold trialCellMidpoint trialMesh
    dsimp only [tNum, tDen, hNum, hDen]
    push_cast; field_simp; ring
  have htp : ((IBox2.ofRat (21 * tDen) (200 * tDen + 2 * tNum)).add
      (IBox2.ofRat (179 * tDen) (200 * tDen + 36280 * tNum))).mem (trialProfileValue j) := by
    unfold trialProfileValue
    exact IBox2.mem_add h1 h2
  have hhc : (IBox2.ofRat (hNum * 10000000000000000) (hDen * 212181325411832)).mem
      ((trialMesh : ℝ) / (cNorm : ℝ)) := by
    have hm := IBox2.mem_ofRat (hNum * 10000000000000000) (den := hDen * 212181325411832) (by positivity)
    convert hm using 1
    unfold trialMesh cNorm
    dsimp only [hNum, hDen]
    push_cast; field_simp; ring
  have hsq := IBox2.mem_mulFast htp htp
  rw [← sq] at hsq
  exact IBox2.mem_mulFast hhc hsq

private lemma mem_uBox (e j : ℕ) :
    (uBox e j).mem ((trialCellMidpoint j : ℝ) ^ e * Real.exp (-(j : ℝ) / 4000)) := by
  unfold uBox
  have ht : (IBox2.ofRat ((2 * (j : ℤ) + 1) * 2742997) (2 * 2624989 * 98304)).mem
      (trialCellMidpoint j : ℝ) := by
    have hm := IBox2.mem_ofRat ((2 * (j : ℤ) + 1) * 2742997) (den := 2 * 2624989 * 98304) (by norm_num)
    convert hm using 1
    unfold trialCellMidpoint trialMesh
    push_cast; field_simp; ring
  have hexp : (IBox2.expSplit2 (-(j : ℤ)) 4000).mem (Real.exp (-(j : ℝ) / 4000)) := by
    have hm := IBox2.mem_expSplit2 (-(j : ℤ)) (den := 4000) (by norm_num)
    convert hm using 1; push_cast; ring_nf
  exact IBox2.mem_mulFast (IBox2.mem_pow ht e) hexp

private lemma mem_cutSumTVBox (e : ℕ) (L : List ℕ) :
    (cutSumTVBox e L).mem
      (cutSumTV (fun j => ((trialMesh : ℝ) / (cNorm : ℝ)) * trialProfileValue j ^ 2)
        (fun j => (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(j : ℝ) / 4000)) L) := by
  match L with
  | [] => simpa [cutSumTVBox, cutSumTV] using IBox2.mem_ofInt 0
  | [_] => simpa [cutSumTVBox, cutSumTV] using IBox2.mem_ofInt 0
  | a :: b :: rest =>
      simp only [cutSumTVBox, cutSumTV]
      exact IBox2.mem_add
        (IBox2.mem_mulFast (mem_vUbBox a) (IBox2.mem_sub (mem_uBox e b) (mem_uBox e a)))
        (mem_cutSumTVBox e (b :: rest))

private lemma cutSumTV_mono_v (v1 v2 u : ℕ → ℝ) (hv : ∀ j, v1 j ≤ v2 j) :
    ∀ L : List ℕ, (∀ a b, L.Pairwise (· ≤ ·) → True) →
      L.Pairwise (· ≤ ·) → (∀ a b, a ≤ b → u a ≤ u b) →
      cutSumTV v1 u L ≤ cutSumTV v2 u L
  | [], _, _, _ => le_refl _
  | [_], _, _, _ => le_refl _
  | a :: b :: rest, _, hpair, hu => by
      simp only [cutSumTV]
      have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (by simp)
      have hrest : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
      have hdiff : 0 ≤ u b - u a := sub_nonneg.mpr (hu a b hab)
      exact add_le_add (mul_le_mul_of_nonneg_right (hv a) hdiff)
        (cutSumTV_mono_v v1 v2 u hv (b :: rest) (fun _ _ _ => trivial) hrest hu)

private lemma normWeight_le_vUb (C j : ℕ) :
    normWeight C j ≤ ((trialMesh : ℝ) / (cNorm : ℝ)) * trialProfileValue j ^ 2 := by
  unfold normWeight
  have hrho : rhoBar C j ≤ 1 := rhoBar_le_one C j
  have hmesh : 0 ≤ (trialMesh : ℝ) / (cNorm : ℝ) := by unfold trialMesh cNorm; positivity
  have htp : 0 ≤ trialProfileValue j ^ 2 := sq_nonneg _
  nlinarith

theorem norm_shellGenPoly_tv_le {C e m : ℕ} (hC : 0 < C) (he : 1 ≤ e) (he12 : e ≤ 12)
    (hm0 : 0 < m) (hmM : m < 524288) :
    ‖shellGenPoly C e (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)‖ ≤
      ((vHiNum e : ℝ) / (10 : ℝ) ^ 15) / (2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ))) := by
  have he_mem : e ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hval := List.all_eq_true.mp tvCuts_valid e he_mem
  simp only [decide_eq_true_eq] at hval
  rcases hval with ⟨hhead, hlast, hpair⟩
  have habel := norm_shellGenPoly_tv_abel_le (M := 524288) (C := C) (e := e) (m := m)
    hC he he12 hm0 hmM (tvCuts e) hhead hlast hpair
  dsimp only at habel
  refine habel.trans ?_
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ)) := by
    have h1 : 0 < Real.pi * (m : ℝ) / (524288 : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0; positivity
    have h2 : Real.pi * (m : ℝ) / (524288 : ℝ) < Real.pi := by
      have : (m : ℝ) < (524288 : ℝ) := by exact_mod_cast hmM
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 524288)]
      nlinarith [Real.pi_pos]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  refine div_le_div_of_nonneg_right ?_ hsin_pos.le
  set u : ℕ → ℝ := fun j => (trialCellMidpoint j : ℝ) ^ e * Real.exp (-(j : ℝ) / 4000)
  set vUb : ℕ → ℝ := fun j => ((trialMesh : ℝ) / (cNorm : ℝ)) * trialProfileValue j ^ 2
  have hu_nn : ∀ j, 0 ≤ u j := fun j => by
    dsimp only [u]; exact mul_nonneg (pow_nonneg (by unfold trialCellMidpoint trialMesh; positivity) e) (Real.exp_pos _).le
  have hcut_le : cutSumTV (normWeight C) u (tvCuts e) ≤ cutSumTV vUb u (tvCuts e) := by
    have hle_end : ∀ j ∈ tvCuts e, j ≤ 4000 * e - 1 := by
      intro j hj
      unfold tvCuts at hj
      rw [List.mem_append, List.mem_filter, List.mem_singleton] at hj
      rcases hj with ⟨⟨_, hlt⟩, _⟩ | rfl
      · simp only [decide_eq_true_eq] at hlt; omega
      · omega
    have hstep : ∀ L : List ℕ, L.Pairwise (· ≤ ·) → (∀ j ∈ L, j ≤ 4000 * e - 1) →
        cutSumTV (normWeight C) u L ≤ cutSumTV vUb u L := by
      intro L
      induction L with
      | nil => intro _ _; simp [cutSumTV]
      | cons a rest ih =>
          cases rest with
          | nil => intro _ _; simp [cutSumTV]
          | cons b tl =>
              intro hp hbd
              simp only [cutSumTV]
              have hab : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
              have hb_end : b ≤ 4000 * e - 1 := hbd b (by simp)
              have hu_ab : u a ≤ u b := by
                have hmono : ∀ k, a ≤ k → k ≤ b → u a ≤ u k := by
                  intro k hak hkb
                  induction k with
                  | zero => have : a = 0 := by omega; subst this; exact le_refl _
                  | succ n ihn =>
                      by_cases h : a ≤ n
                      · exact (ihn h (by omega)).trans (midpoint_pow_exp_monotone_le (e := e) (j := n) (by omega))
                      · have : a = n + 1 := by omega; subst this; exact le_refl _
                exact hmono b hab (le_refl b)
              have hdiff : 0 ≤ u b - u a := sub_nonneg.mpr hu_ab
              exact add_le_add (mul_le_mul_of_nonneg_right (normWeight_le_vUb C a) hdiff)
                (ih (List.pairwise_cons.mp hp).2 (fun x hx => hbd x (by simp [hx])))
    exact hstep (tvCuts e) hpair hle_end
  have hnum_le : 2 * (normWeight C 0 * u 0) +
      2 * (cutSumTV (normWeight C) u (tvCuts e) + normWeight C (4000 * e) * u (4000 * e)) ≤
      2 * (vUb 0 * u 0) +
      2 * (cutSumTV vUb u (tvCuts e) + vUb (4000 * e) * u (4000 * e)) := by
    have h0 := mul_le_mul_of_nonneg_right (normWeight_le_vUb C 0) (hu_nn 0)
    have h1 := mul_le_mul_of_nonneg_right (normWeight_le_vUb C (4000 * e)) (hu_nn (4000 * e))
    linarith
  have hbox_mem : (tvAbelNumBox e).mem
      (2 * (vUb 0 * u 0) + 2 * (cutSumTV vUb u (tvCuts e) + vUb (4000 * e) * u (4000 * e))) := by
    unfold tvAbelNumBox
    have h0 := IBox2.mem_mulFast (mem_vUbBox 0) (mem_uBox e 0)
    have ht := IBox2.mem_add (mem_cutSumTVBox e (tvCuts e))
      (IBox2.mem_mulFast (mem_vUbBox (4000 * e)) (mem_uBox e (4000 * e)))
    have hs := IBox2.mem_add h0 ht
    convert IBox2.mem_add hs hs using 1; ring
  have hchk := List.all_eq_true.mp tvAbelNumBox_check e he_mem
  simp only [decide_eq_true_eq] at hchk
  have hsc : (0 : ℝ) < (iScale2 : ℝ) := by unfold iScale2; positivity
  have hhi_le : ((tvAbelNumBox e).hi : ℝ) / (iScale2 : ℝ) ≤ (vHiNum e : ℝ) / (10 : ℝ) ^ 15 := by
    rw [div_le_div_iff₀ hsc (by positivity : (0 : ℝ) < (10 : ℝ) ^ 15)]
    have hchk_r : ((tvAbelNumBox e).hi : ℝ) * 1000000000000000 ≤ (vHiNum e : ℝ) * (iScale2 : ℝ) := by
      exact_mod_cast hchk
    linarith [show (10 : ℝ) ^ 15 = 1000000000000000 by norm_num]
  exact hnum_le.trans (hbox_mem.2.trans hhi_le)

/-!
### Section 2: Abel Summation Bounds for `Q_k` (`radialDFTWeight`)
-/

private lemma exp_pos_le_of_decide {b : ℕ} {ub : ℤ}
    (hchk : decide ((IBox2.expSplit2 (b : ℤ) 4000).hi ≤ ub * iScale2) = true) :
    Real.exp ((b : ℝ) / 4000) ≤ (ub : ℝ) := by
  simp only [decide_eq_true_eq] at hchk
  have h := IBox2.mem_expSplit2 (b : ℤ) (den := 4000) (by norm_num)
  have hsc : (0 : ℝ) < (iScale2 : ℝ) := by unfold iScale2; positivity
  have h1 : Real.exp ((b : ℝ) / 4000) ≤ ((IBox2.expSplit2 (b : ℤ) 4000).hi : ℝ) / (iScale2 : ℝ) := by
    convert h.2 using 1; push_cast; rfl
  have h2 : ((IBox2.expSplit2 (b : ℤ) 4000).hi : ℝ) / (iScale2 : ℝ) ≤ (ub : ℝ) := by
    rw [div_le_iff₀ hsc]; exact_mod_cast hchk
  exact h1.trans h2

private lemma exp_60000_le : Real.exp ((60000 : ℝ) / 4000) ≤ 3269018 :=
  exp_pos_le_of_decide (by decide +kernel)
private lemma exp_80000_le : Real.exp ((80000 : ℝ) / 4000) ≤ 485165196 :=
  exp_pos_le_of_decide (by decide +kernel)
private lemma exp_84648_le : Real.exp ((84648 : ℝ) / 4000) ≤ 1552300000 :=
  exp_pos_le_of_decide (by decide +kernel)
private lemma exp_89197_le : Real.exp ((89197 : ℝ) / 4000) ≤ 4844871243 :=
  exp_pos_le_of_decide (by decide +kernel)
private lemma exp_95599_le : Real.exp ((95599 : ℝ) / 4000) ≤ 24001483584 :=
  exp_pos_le_of_decide (by decide +kernel)
private lemma exp_98264_le : Real.exp ((98264 : ℝ) / 4000) ≤ 46722261909 :=
  exp_pos_le_of_decide (by decide +kernel)

private lemma radialU_mono {r1 r2 : ℕ} (h : r1 ≤ r2) : radialU r1 ≤ radialU r2 := by
  unfold radialU trialMesh
  have hr : (r1 : ℝ) ≤ (r2 : ℝ) := by exact_mod_cast h
  have hm : (0 : ℝ) ≤ (2742997 : ℝ) / ((2624989 : ℝ) * 98304) := by positivity
  push_cast; nlinarith

private lemma norm_radial_piece_nonneg {a b k m : ℕ} (hab : a < b) (hm0 : 0 < m) (hmM : m < 524288)
    {U : ℝ} (hU : 0 ≤ U) (hlo : 0 ≤ radialU a) (hhi : radialU (b - 1) ≤ U) :
    ‖∑ r ∈ Finset.Ico a b,
      ((radialU r ^ k * Real.exp ((r : ℝ) / 4000) : ℝ) : ℂ) *
        (star (rootOfUnity 524288 ^ m)) ^ r‖ ≤
      2 * U ^ k * Real.exp ((b : ℝ) / 4000) /
        (2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ))) := by
  set w : ℂ := rootOfUnity 524288 ^ m
  set g : ℕ → ℝ := fun j => radialU (a + j) ^ k * Real.exp (((a + j : ℕ) : ℝ) / 4000)
  have hconj : ‖∑ r ∈ Finset.Ico a b,
      ((radialU r ^ k * Real.exp ((r : ℝ) / 4000) : ℝ) : ℂ) * (star w) ^ r‖ =
      ‖∑ j ∈ Finset.range (b - a), (g j : ℂ) * w ^ j‖ := by
    rw [← Complex.norm_conj]
    have hstar : (starRingEnd ℂ) (∑ r ∈ Finset.Ico a b,
        ((radialU r ^ k * Real.exp ((r : ℝ) / 4000) : ℝ) : ℂ) * (star w) ^ r) =
        w ^ a * ∑ j ∈ Finset.range (b - a), (g j : ℂ) * w ^ j := by
      rw [map_sum, Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, Complex.conj_ofReal, map_pow]
      change ((radialU (a + j) ^ k * Real.exp (((a + j : ℕ) : ℝ) / 4000) : ℝ) : ℂ) *
          (star (star w)) ^ (a + j) = _
      rw [star_star, pow_add]; dsimp only [g]; ring
    rw [hstar, norm_mul, norm_pow, rootOfUnity_norm, one_pow, one_mul]
  rw [hconj]
  have hg_nn : ∀ j, 0 ≤ g j := fun j => by
    dsimp only [g]
    have h1 : 0 ≤ radialU (a + j) := hlo.trans (radialU_mono (Nat.le_add_right a j))
    exact mul_nonneg (pow_nonneg h1 k) (Real.exp_pos _).le
  have htv := norm_genPoly_tv_le (N := b - a) (M := 524288) (m := m) (by omega) hm0 hmM g hg_nn
  refine htv.trans ?_
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ)) := by
    have h1 : 0 < Real.pi * (m : ℝ) / (524288 : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0; positivity
    have h2 : Real.pi * (m : ℝ) / (524288 : ℝ) < Real.pi := by
      have : (m : ℝ) < (524288 : ℝ) := by exact_mod_cast hmM
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 524288)]; nlinarith [Real.pi_pos]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  refine div_le_div_of_nonneg_right ?_ hsin_pos.le
  have hg_mono : ∀ j, g j ≤ g (j + 1) := fun j => by
    dsimp only [g]
    have hu1 : 0 ≤ radialU (a + j) := hlo.trans (radialU_mono (Nat.le_add_right a j))
    have hu2 : radialU (a + j) ≤ radialU (a + (j + 1)) := radialU_mono (by omega)
    have he2 : Real.exp (((a + j : ℕ) : ℝ) / 4000) ≤ Real.exp (((a + (j + 1) : ℕ) : ℝ) / 4000) := by
      apply Real.exp_le_exp.mpr; push_cast; linarith
    exact mul_le_mul (pow_le_pow_left₀ hu1 hu2 k) he2 (Real.exp_pos _).le (pow_nonneg (hu1.trans hu2) k)
  have hsum_abs : ∑ j ∈ Finset.range (b - a - 1), |g (j + 1) - g j| = g (b - a - 1) - g 0 := by
    have h1 : ∑ j ∈ Finset.range (b - a - 1), |g (j + 1) - g j| =
        ∑ j ∈ Finset.range (b - a - 1), (g (j + 1) - g j) :=
      Finset.sum_congr rfl (fun j _ => abs_of_nonneg (sub_nonneg.mpr (hg_mono j)))
    rw [h1, Finset.sum_range_sub]
  rw [hsum_abs]
  have hglast : g (b - a - 1) ≤ U ^ k * Real.exp ((b : ℝ) / 4000) := by
    dsimp only [g]
    have hab1 : a + (b - a - 1) = b - 1 := by omega
    rw [hab1]
    have hu0 : 0 ≤ radialU (b - 1) := hlo.trans (radialU_mono (by omega))
    have he : Real.exp (((b - 1 : ℕ) : ℝ) / 4000) ≤ Real.exp ((b : ℝ) / 4000) := by
      apply Real.exp_le_exp.mpr
      have : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b 1
      linarith
    exact mul_le_mul (pow_le_pow_left₀ hu0 hhi k) he (Real.exp_pos _).le (pow_nonneg hU k)
  linarith

private lemma norm_radial_piece_nonpos {a b k m : ℕ} (hab : a < b) (hm0 : 0 < m) (hmM : m < 524288)
    {U : ℝ} (hU : 0 ≤ U) (hlo : -U ≤ radialU a) (hhi : radialU (b - 1) ≤ 0) :
    ‖∑ r ∈ Finset.Ico a b,
      ((radialU r ^ k * Real.exp ((r : ℝ) / 4000) : ℝ) : ℂ) *
        (star (rootOfUnity 524288 ^ m)) ^ r‖ ≤
      4 * U ^ k * Real.exp ((b : ℝ) / 4000) /
        (2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ))) := by
  set w : ℂ := rootOfUnity 524288 ^ m
  set f : ℕ → ℝ := fun j => (-radialU (a + j)) ^ k
  set e : ℕ → ℝ := fun j => Real.exp (((a + j : ℕ) : ℝ) / 4000)
  set g : ℕ → ℝ := fun j => f j * e j
  have hconj : ‖∑ r ∈ Finset.Ico a b,
      ((radialU r ^ k * Real.exp ((r : ℝ) / 4000) : ℝ) : ℂ) * (star w) ^ r‖ =
      ‖∑ j ∈ Finset.range (b - a), (g j : ℂ) * w ^ j‖ := by
    rw [← Complex.norm_conj]
    have hstar : (starRingEnd ℂ) (∑ r ∈ Finset.Ico a b,
        ((radialU r ^ k * Real.exp ((r : ℝ) / 4000) : ℝ) : ℂ) * (star w) ^ r) =
        ((-1 : ℂ) ^ k * w ^ a) * ∑ j ∈ Finset.range (b - a), (g j : ℂ) * w ^ j := by
      rw [map_sum, Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, Complex.conj_ofReal, map_pow]
      change ((radialU (a + j) ^ k * Real.exp (((a + j : ℕ) : ℝ) / 4000) : ℝ) : ℂ) *
          (star (star w)) ^ (a + j) = _
      rw [star_star, pow_add]; dsimp only [g, f, e]
      have hneg : ((-1 : ℂ) ^ k) * (((-radialU (a + j)) ^ k : ℝ) : ℂ) = ((radialU (a + j) ^ k : ℝ) : ℂ) := by
        push_cast; rw [← mul_pow]; congr 1; ring
      calc ((radialU (a + j) ^ k * Real.exp (((a + j : ℕ) : ℝ) / 4000) : ℝ) : ℂ) * (w ^ a * w ^ j)
          = ((radialU (a + j) ^ k : ℝ) : ℂ) * ((Real.exp (((a + j : ℕ) : ℝ) / 4000) : ℝ) : ℂ) * (w ^ a * w ^ j) := by
              push_cast; ring
        _ = ((-1 : ℂ) ^ k * (((-radialU (a + j)) ^ k : ℝ) : ℂ)) *
              ((Real.exp (((a + j : ℕ) : ℝ) / 4000) : ℝ) : ℂ) * (w ^ a * w ^ j) := by rw [hneg]
        _ = (-1 : ℂ) ^ k * w ^ a * ((((-radialU (a + j)) ^ k * Real.exp (((a + j : ℕ) : ℝ) / 4000) : ℝ) : ℂ) * w ^ j) := by
              push_cast; ring
    rw [hstar, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, rootOfUnity_norm, one_pow, one_mul]
  rw [hconj]
  -- Bound g j on range (b - a) by defining g' = if j < b - a then g j else 0
  set g' : ℕ → ℝ := fun j => if j < b - a then g j else 0
  have heq_sum : ∑ j ∈ Finset.range (b - a), (g j : ℂ) * w ^ j =
      ∑ j ∈ Finset.range (b - a), (g' j : ℂ) * w ^ j := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj; simp [g', hj]
  rw [heq_sum]
  have hf_nn : ∀ j < b - a, 0 ≤ f j := fun j hj => by
    dsimp only [f]
    have : radialU (a + j) ≤ 0 := (radialU_mono (by omega : a + j ≤ b - 1)).trans hhi
    exact pow_nonneg (by linarith) k
  have hg'_nn : ∀ j, 0 ≤ g' j := fun j => by
    dsimp only [g']
    split_ifs with h
    · exact mul_nonneg (hf_nn j h) (Real.exp_pos _).le
    · exact le_refl 0
  have htv := norm_genPoly_tv_le (N := b - a) (M := 524288) (m := m) (by omega) hm0 hmM g' hg'_nn
  refine htv.trans ?_
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ)) := by
    have h1 : 0 < Real.pi * (m : ℝ) / (524288 : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0; positivity
    have h2 : Real.pi * (m : ℝ) / (524288 : ℝ) < Real.pi := by
      have : (m : ℝ) < (524288 : ℝ) := by exact_mod_cast hmM
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 524288)]; nlinarith [Real.pi_pos]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  refine div_le_div_of_nonneg_right ?_ hsin_pos.le
  have hf_anti : ∀ j, j + 1 < b - a → f (j + 1) ≤ f j := fun j hj => by
    dsimp only [f]
    have h1 : 0 ≤ -radialU (a + (j + 1)) := by
      have := (radialU_mono (by omega : a + (j + 1) ≤ b - 1)).trans hhi; linarith
    have h2 : -radialU (a + (j + 1)) ≤ -radialU (a + j) := by
      have := radialU_mono (by omega : a + j ≤ a + (j + 1)); linarith
    exact pow_le_pow_left₀ h1 h2 k
  have he_mono : ∀ j, e j ≤ e (j + 1) := fun j => by
    dsimp only [e]; apply Real.exp_le_exp.mpr; push_cast; linarith
  have he_le_last : ∀ j < b - a, e j ≤ e (b - a - 1) := fun j hj => by
    dsimp only [e]; apply Real.exp_le_exp.mpr
    have : ((a + j : ℕ) : ℝ) ≤ ((a + (b - a - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : a + j ≤ a + (b - a - 1))
    linarith
  have hf_le_0 : ∀ j < b - a, f j ≤ f 0 := fun j hj => by
    dsimp only [f]
    have h1 : 0 ≤ -radialU (a + j) := by
      have := (radialU_mono (by omega : a + j ≤ b - 1)).trans hhi; linarith
    have h2 : -radialU (a + j) ≤ -radialU (a + 0) := by
      have := radialU_mono (by omega : a + 0 ≤ a + j); linarith
    exact pow_le_pow_left₀ h1 h2 k
  have hstep_abs : ∑ j ∈ Finset.range (b - a - 1), |g' (j + 1) - g' j| ≤
      f 0 * (e (b - a - 1) - e 0) + e (b - a - 1) * (f 0 - f (b - a - 1)) := by
    have hsum1 : ∑ j ∈ Finset.range (b - a - 1), |g' (j + 1) - g' j| ≤
        ∑ j ∈ Finset.range (b - a - 1), (f 0 * (e (j + 1) - e j) + e (b - a - 1) * (f j - f (j + 1))) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have hj1 : j + 1 < b - a := by omega
      have hj0 : j < b - a := by omega
      simp only [g', hj1, hj0, ↓reduceIte, g]
      have hdecomp : f (j + 1) * e (j + 1) - f j * e j =
          f (j + 1) * (e (j + 1) - e j) - (f j - f (j + 1)) * e j := by ring
      rw [hdecomp]
      have h1 : |f (j + 1) * (e (j + 1) - e j) - (f j - f (j + 1)) * e j| ≤
          |f (j + 1) * (e (j + 1) - e j)| + |(f j - f (j + 1)) * e j| := abs_sub _ _
      have ha : |f (j + 1) * (e (j + 1) - e j)| = f (j + 1) * (e (j + 1) - e j) :=
        abs_of_nonneg (mul_nonneg (hf_nn (j + 1) hj1) (sub_nonneg.mpr (he_mono j)))
      have hb : |(f j - f (j + 1)) * e j| = (f j - f (j + 1)) * e j :=
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hf_anti j hj1)) (Real.exp_pos _).le)
      have ha2 : f (j + 1) * (e (j + 1) - e j) ≤ f 0 * (e (j + 1) - e j) :=
        mul_le_mul_of_nonneg_right (hf_le_0 (j + 1) hj1) (sub_nonneg.mpr (he_mono j))
      have hb2 : (f j - f (j + 1)) * e j ≤ e (b - a - 1) * (f j - f (j + 1)) := by
        have := mul_le_mul_of_nonneg_left (he_le_last j hj0) (sub_nonneg.mpr (hf_anti j hj1))
        linarith
      linarith
    refine hsum1.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub]
    have htele2 : ∑ j ∈ Finset.range (b - a - 1), (f j - f (j + 1)) = f 0 - f (b - a - 1) := by
      have := Finset.sum_range_sub (fun j => -f j) (b - a - 1)
      simp only [sub_neg_eq_add] at this
      have hrew : ∑ j ∈ Finset.range (b - a - 1), (f j - f (j + 1)) =
          ∑ j ∈ Finset.range (b - a - 1), (-f (j + 1) + f j) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      rw [hrew, this]; ring
    rw [htele2]
  have hg0 : g' 0 = f 0 * e 0 := by simp [g', g, show 0 < b - a by omega]
  have hglast : g' (b - a - 1) = f (b - a - 1) * e (b - a - 1) := by
    simp [g', g, show b - a - 1 < b - a by omega]
  have hf0_le : f 0 ≤ U ^ k := by
    dsimp only [f]
    have h1 : 0 ≤ -radialU (a + 0) := by
      have := (radialU_mono (by omega : a + 0 ≤ b - 1)).trans hhi; linarith
    exact pow_le_pow_left₀ h1 (by simp; linarith) k
  have helast_le : e (b - a - 1) ≤ Real.exp ((b : ℝ) / 4000) := by
    dsimp only [e]; apply Real.exp_le_exp.mpr
    have : ((a + (b - a - 1) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : a + (b - a - 1) ≤ b)
    linarith
  have hfe_le : f 0 * e (b - a - 1) ≤ U ^ k * Real.exp ((b : ℝ) / 4000) :=
    mul_le_mul hf0_le helast_le (Real.exp_pos _).le (pow_nonneg hU k)
  have hf0_nn : 0 ≤ f 0 := hf_nn 0 (by omega)
  have he0_nn : 0 ≤ e 0 := (Real.exp_pos _).le
  have hflast_nn : 0 ≤ f (b - a - 1) := hf_nn (b - a - 1) (by omega)
  have helast_nn : 0 ≤ e (b - a - 1) := (Real.exp_pos _).le
  have he0_le : e 0 ≤ e (b - a - 1) := he_le_last 0 (by omega)
  have hflast_le : f (b - a - 1) ≤ f 0 := hf_le_0 (b - a - 1) (by omega)
  rw [hg0, hglast]
  nlinarith [hstep_abs, hfe_le]

def qNumHi0 : List ℕ := [17852679342, 1330694001, 191813146, 49717851, 18992047, 10510895, 7701261, 6457258, 5683631, 5080737, 4563341, 4104489, 3693361]
def qNumHi1 : List ℕ := [48002967168, 5760356061, 691242728, 82949128, 9953896, 1194468, 143337, 17201, 2065, 248, 30, 4, 1]
def qNumHi2 : List ℕ := [93444523818, 14016678573, 2102501786, 315375268, 47306291, 7095944, 1064392, 159659, 23949, 3593, 539, 81, 13]

def qNumHi (s k : ℕ) : ℕ :=
  if s = 0 then qNumHi0.getD k 0
  else if s = 1 then qNumHi1.getD k 0
  else qNumHi2.getD k 0

private lemma radialU_cut_bounds :
    -(9 / 10 : ℝ) ≤ radialU 0 ∧ radialU 59999 ≤ 0 ∧
    -(27 / 100 : ℝ) ≤ radialU 60000 ∧ radialU 79999 ≤ 0 ∧
    -(5 / 100 : ℝ) ≤ radialU 80000 ∧ radialU 84647 ≤ 0 ∧
    (0 : ℝ) ≤ radialU 84648 ∧ radialU 89196 ≤ 5 / 100 ∧
    (0 : ℝ) ≤ radialU 89197 ∧ radialU 95598 ≤ 12 / 100 ∧
    (0 : ℝ) ≤ radialU 95599 ∧ radialU 98263 ≤ 15 / 100 := by
  unfold radialU trialMesh
  norm_num

private lemma qNumHi0_check :
    (List.range 13).all (fun k =>
      decide ((4 * 3269018 * 9 ^ k * 10 ^ k + 4 * 485165196 * 27 ^ k +
        4 * 1552300000 * 5 ^ k + 2 * 4844871243 * 5 ^ k) ≤ qNumHi0.getD k 0 * 100 ^ k)) = true := by
  decide

private lemma qNumHi1_check :
    (List.range 13).all (fun k =>
      decide (2 * 24001483584 * 12 ^ k ≤ qNumHi1.getD k 0 * 100 ^ k)) = true := by
  decide

private lemma qNumHi2_check :
    (List.range 13).all (fun k =>
      decide (2 * 46722261909 * 15 ^ k ≤ qNumHi2.getD k 0 * 100 ^ k)) = true := by
  decide

private lemma radialDFTWeight_eq_sum_star (A B_end k m : ℕ) :
    radialDFTWeight 524288 (1 / 4000) A B_end k m =
      ∑ r ∈ Finset.Ico A B_end,
        ((radialU r ^ k * Real.exp ((r : ℝ) / 4000) : ℝ) : ℂ) *
          (star (rootOfUnity 524288 ^ m)) ^ r := by
  unfold radialDFTWeight
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [mul_pow, ← Complex.exp_nat_mul]
  have h1 : Complex.exp ((r : ℂ) * ((1 / 4000 : ℝ) : ℂ)) = ((Real.exp ((r : ℝ) / 4000) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [h1]; push_cast; ring

theorem norm_radialDFTWeight_abel_shell0 {k m : ℕ} (hk : k < 13) (hm0 : 0 < m) (hmM : m < 524288) :
    ‖radialDFTWeight 524288 (1 / 4000) 0 89197 k m‖ ≤
      (qNumHi 0 k : ℝ) / (2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ))) := by
  rw [radialDFTWeight_eq_sum_star]
  set f : ℕ → ℂ := fun r =>
    ((radialU r ^ k * Real.exp ((r : ℝ) / 4000) : ℝ) : ℂ) * (star (rootOfUnity 524288 ^ m)) ^ r
  have hsp : ∑ r ∈ Finset.Ico 0 89197, f r =
      (∑ r ∈ Finset.Ico 0 60000, f r) + (∑ r ∈ Finset.Ico 60000 80000, f r) +
      (∑ r ∈ Finset.Ico 80000 84648, f r) + (∑ r ∈ Finset.Ico 84648 89197, f r) := by
    rw [← Finset.sum_Ico_consecutive f (by omega : 0 ≤ 60000) (by omega : 60000 ≤ 80000),
      ← Finset.sum_Ico_consecutive f (by omega : 0 ≤ 80000) (by omega : 80000 ≤ 84648),
      ← Finset.sum_Ico_consecutive f (by omega : 0 ≤ 84648) (by omega : 84648 ≤ 89197)]
  rw [hsp]
  have hc := radialU_cut_bounds
  have hp1 := norm_radial_piece_nonpos (a := 0) (b := 60000) (k := k) (m := m) (by omega) hm0 hmM (by norm_num) hc.1 hc.2.1
  have hp2 := norm_radial_piece_nonpos (a := 60000) (b := 80000) (k := k) (m := m) (by omega) hm0 hmM (by norm_num) hc.2.2.1 hc.2.2.2.1
  have hp3 := norm_radial_piece_nonpos (a := 80000) (b := 84648) (k := k) (m := m) (by omega) hm0 hmM (by norm_num) hc.2.2.2.2.1 hc.2.2.2.2.2.1
  have hp4 := norm_radial_piece_nonneg (a := 84648) (b := 89197) (k := k) (m := m) (by omega) hm0 hmM (by norm_num) hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1
  have htri : ‖(∑ r ∈ Finset.Ico 0 60000, f r) + (∑ r ∈ Finset.Ico 60000 80000, f r) +
      (∑ r ∈ Finset.Ico 80000 84648, f r) + (∑ r ∈ Finset.Ico 84648 89197, f r)‖ ≤
      ‖∑ r ∈ Finset.Ico 0 60000, f r‖ + ‖∑ r ∈ Finset.Ico 60000 80000, f r‖ +
      ‖∑ r ∈ Finset.Ico 80000 84648, f r‖ + ‖∑ r ∈ Finset.Ico 84648 89197, f r‖ := by
    calc _ ≤ ‖(∑ r ∈ Finset.Ico 0 60000, f r) + (∑ r ∈ Finset.Ico 60000 80000, f r) +
            (∑ r ∈ Finset.Ico 80000 84648, f r)‖ + ‖∑ r ∈ Finset.Ico 84648 89197, f r‖ := norm_add_le _ _
      _ ≤ ‖(∑ r ∈ Finset.Ico 0 60000, f r) + (∑ r ∈ Finset.Ico 60000 80000, f r)‖ +
            ‖∑ r ∈ Finset.Ico 80000 84648, f r‖ + ‖∑ r ∈ Finset.Ico 84648 89197, f r‖ := add_le_add_right (norm_add_le _ _) _
      _ ≤ _ := add_le_add_right (add_le_add_right (norm_add_le _ _) _) _
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ)) := by
    have h1 : 0 < Real.pi * (m : ℝ) / (524288 : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0; positivity
    have h2 : Real.pi * (m : ℝ) / (524288 : ℝ) < Real.pi := by
      have : (m : ℝ) < (524288 : ℝ) := by exact_mod_cast hmM
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 524288)]; nlinarith [Real.pi_pos]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hnum : 4 * (9 / 10 : ℝ) ^ k * Real.exp ((60000 : ℝ) / 4000) +
      4 * (27 / 100 : ℝ) ^ k * Real.exp ((80000 : ℝ) / 4000) +
      4 * (5 / 100 : ℝ) ^ k * Real.exp ((84648 : ℝ) / 4000) +
      2 * (5 / 100 : ℝ) ^ k * Real.exp ((89197 : ℝ) / 4000) ≤ (qNumHi 0 k : ℝ) := by
    have hchk := List.all_eq_true.mp qNumHi0_check k (List.mem_range.mpr hk)
    simp only [decide_eq_true_eq] at hchk
    have hchk_r : (4 * 3269018 * (9 : ℝ) ^ k * (10 : ℝ) ^ k + 4 * 485165196 * (27 : ℝ) ^ k +
        4 * 1552300000 * (5 : ℝ) ^ k + 2 * 4844871243 * (5 : ℝ) ^ k) ≤ (qNumHi0.getD k 0 : ℝ) * (100 : ℝ) ^ k := by
      exact_mod_cast hchk
    have h1 : 4 * (9 / 10 : ℝ) ^ k * Real.exp ((60000 : ℝ) / 4000) ≤ 4 * (9 / 10 : ℝ) ^ k * 3269018 :=
      mul_le_mul_of_nonneg_left exp_60000_le (by positivity)
    have h2 : 4 * (27 / 100 : ℝ) ^ k * Real.exp ((80000 : ℝ) / 4000) ≤ 4 * (27 / 100 : ℝ) ^ k * 485165196 :=
      mul_le_mul_of_nonneg_left exp_80000_le (by positivity)
    have h3 : 4 * (5 / 100 : ℝ) ^ k * Real.exp ((84648 : ℝ) / 4000) ≤ 4 * (5 / 100 : ℝ) ^ k * 1552300000 :=
      mul_le_mul_of_nonneg_left exp_84648_le (by positivity)
    have h4 : 2 * (5 / 100 : ℝ) ^ k * Real.exp ((89197 : ℝ) / 4000) ≤ 2 * (5 / 100 : ℝ) ^ k * 4844871243 :=
      mul_le_mul_of_nonneg_left exp_89197_le (by positivity)
    have h100 : (0 : ℝ) < (100 : ℝ) ^ k := by positivity
    have hmul : (4 * (9 / 10 : ℝ) ^ k * 3269018 + 4 * (27 / 100 : ℝ) ^ k * 485165196 +
        4 * (5 / 100 : ℝ) ^ k * 1552300000 + 2 * (5 / 100 : ℝ) ^ k * 4844871243) * (100 : ℝ) ^ k =
        4 * 3269018 * (9 : ℝ) ^ k * (10 : ℝ) ^ k + 4 * 485165196 * (27 : ℝ) ^ k +
        4 * 1552300000 * (5 : ℝ) ^ k + 2 * 4844871243 * (5 : ℝ) ^ k := by
      have h10 : (9 / 10 : ℝ) ^ k * (100 : ℝ) ^ k = (9 : ℝ) ^ k * (10 : ℝ) ^ k := by
        rw [← mul_pow, ← mul_pow]; congr 1; norm_num
      have h27 : (27 / 100 : ℝ) ^ k * (100 : ℝ) ^ k = (27 : ℝ) ^ k := by
        rw [← mul_pow]; congr 1; norm_num
      have h5 : (5 / 100 : ℝ) ^ k * (100 : ℝ) ^ k = (5 : ℝ) ^ k := by
        rw [← mul_pow]; congr 1; norm_num
      linarith
    have hle : 4 * (9 / 10 : ℝ) ^ k * 3269018 + 4 * (27 / 100 : ℝ) ^ k * 485165196 +
        4 * (5 / 100 : ℝ) ^ k * 1552300000 + 2 * (5 / 100 : ℝ) ^ k * 4844871243 ≤ (qNumHi 0 k : ℝ) := by
      unfold qNumHi; simp only [↓reduceIte]
      nlinarith [hmul, hchk_r, h100]
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum hsin_pos.le
  have hsum_div : 4 * (9 / 10 : ℝ) ^ k * Real.exp ((60000 : ℝ) / 4000) / (2 * Real.sin (Real.pi * (m : ℝ) / 524288)) +
      4 * (27 / 100 : ℝ) ^ k * Real.exp ((80000 : ℝ) / 4000) / (2 * Real.sin (Real.pi * (m : ℝ) / 524288)) +
      4 * (5 / 100 : ℝ) ^ k * Real.exp ((84648 : ℝ) / 4000) / (2 * Real.sin (Real.pi * (m : ℝ) / 524288)) +
      2 * (5 / 100 : ℝ) ^ k * Real.exp ((89197 : ℝ) / 4000) / (2 * Real.sin (Real.pi * (m : ℝ) / 524288)) =
      (4 * (9 / 10 : ℝ) ^ k * Real.exp ((60000 : ℝ) / 4000) +
       4 * (27 / 100 : ℝ) ^ k * Real.exp ((80000 : ℝ) / 4000) +
       4 * (5 / 100 : ℝ) ^ k * Real.exp ((84648 : ℝ) / 4000) +
       2 * (5 / 100 : ℝ) ^ k * Real.exp ((89197 : ℝ) / 4000)) / (2 * Real.sin (Real.pi * (m : ℝ) / 524288)) := by ring
  linarith

theorem norm_radialDFTWeight_abel_shell1 {k m : ℕ} (hk : k < 13) (hm0 : 0 < m) (hmM : m < 524288) :
    ‖radialDFTWeight 524288 (1 / 4000) 89197 95599 k m‖ ≤
      (qNumHi 1 k : ℝ) / (2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ))) := by
  rw [radialDFTWeight_eq_sum_star]
  have hc := radialU_cut_bounds
  have hp := norm_radial_piece_nonneg (a := 89197) (b := 95599) (k := k) (m := m)
    (by omega) hm0 hmM (by norm_num) hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.1
  refine hp.trans ?_
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ)) := by
    have h1 : 0 < Real.pi * (m : ℝ) / (524288 : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0; positivity
    have h2 : Real.pi * (m : ℝ) / (524288 : ℝ) < Real.pi := by
      have : (m : ℝ) < (524288 : ℝ) := by exact_mod_cast hmM
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 524288)]; nlinarith [Real.pi_pos]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  refine div_le_div_of_nonneg_right ?_ hsin_pos.le
  have hchk := List.all_eq_true.mp qNumHi1_check k (List.mem_range.mpr hk)
  simp only [decide_eq_true_eq] at hchk
  have hchk_r : 2 * 24001483584 * (12 : ℝ) ^ k ≤ (qNumHi1.getD k 0 : ℝ) * (100 : ℝ) ^ k := by exact_mod_cast hchk
  have h1 : 2 * (12 / 100 : ℝ) ^ k * Real.exp ((95599 : ℝ) / 4000) ≤ 2 * (12 / 100 : ℝ) ^ k * 24001483584 :=
    mul_le_mul_of_nonneg_left exp_95599_le (by positivity)
  have h12 : (12 / 100 : ℝ) ^ k * (100 : ℝ) ^ k = (12 : ℝ) ^ k := by rw [← mul_pow]; congr 1; norm_num
  have h100 : (0 : ℝ) < (100 : ℝ) ^ k := by positivity
  unfold qNumHi; simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  nlinarith

theorem norm_radialDFTWeight_abel_shell2 {k m : ℕ} (hk : k < 13) (hm0 : 0 < m) (hmM : m < 524288) :
    ‖radialDFTWeight 524288 (1 / 4000) 95599 98264 k m‖ ≤
      (qNumHi 2 k : ℝ) / (2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ))) := by
  rw [radialDFTWeight_eq_sum_star]
  have hc := radialU_cut_bounds
  have hp := norm_radial_piece_nonneg (a := 95599) (b := 98264) (k := k) (m := m)
    (by omega) hm0 hmM (by norm_num) hc.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2
  refine hp.trans ?_
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ)) := by
    have h1 : 0 < Real.pi * (m : ℝ) / (524288 : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0; positivity
    have h2 : Real.pi * (m : ℝ) / (524288 : ℝ) < Real.pi := by
      have : (m : ℝ) < (524288 : ℝ) := by exact_mod_cast hmM
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 524288)]; nlinarith [Real.pi_pos]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  refine div_le_div_of_nonneg_right ?_ hsin_pos.le
  have hchk := List.all_eq_true.mp qNumHi2_check k (List.mem_range.mpr hk)
  simp only [decide_eq_true_eq] at hchk
  have hchk_r : 2 * 46722261909 * (15 : ℝ) ^ k ≤ (qNumHi2.getD k 0 : ℝ) * (100 : ℝ) ^ k := by exact_mod_cast hchk
  have h1 : 2 * (15 / 100 : ℝ) ^ k * Real.exp ((98264 : ℝ) / 4000) ≤ 2 * (15 / 100 : ℝ) ^ k * 46722261909 :=
    mul_le_mul_of_nonneg_left exp_98264_le (by positivity)
  have h15 : (15 / 100 : ℝ) ^ k * (100 : ℝ) ^ k = (15 : ℝ) ^ k := by rw [← mul_pow]; congr 1; norm_num
  have h100 : (0 : ℝ) < (100 : ℝ) ^ k := by positivity
  unfold qNumHi; simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
  nlinarith

/-!
### Section 3: 7-Term Collapsed Constants `C_0 .. C_6`
-/

def cCollapsedHi : List ℕ := [24677290377847161391144194, 31905573935789477557194, 8749672499911501502, 1002572548918230, 72638398911, 3001438, 69]

private def entryCollapsedNum (s : ℕ) (entry : List ℕ × List ℤ) : ℕ :=
  let qSum := ((List.range 13).map (fun k => (entry.2.getD k 0).natAbs * qNumHi s k)).sum
  let pProd := (entry.1.map vHiNum).prod
  qSum * pProd

private def collapsedNumForLen (d : ℕ) : ℕ :=
  ([0, 1, 2] : List ℕ).foldl (fun acc s =>
    acc + ((mergedTrialTuplesLit.filter (fun e => decide (e.1.length = d))).map (entryCollapsedNum s)).sum) 0

private lemma cCollapsedHi_check :
    (List.range 7).all (fun d =>
      decide (collapsedNumForLen d ≤ cCollapsedHi.getD d 0 * 10 ^ (10 + 15 * d))) = true := by
  decide

private lemma mergedTrialTuplesLit_e_bounds :
    mergedTrialTuplesLit.all (fun entry =>
      decide (entry.1.length ≤ 6) && entry.1.all (fun e => decide (1 ≤ e ∧ e ≤ 12))) = true := by
  decide

private lemma inv_two_sin_le {m a : ℕ} (ha0 : 0 < a) (ham : a ≤ m) (hmH : m ≤ 262144)
    (ha_small : Real.pi * (a : ℝ) / (524288 : ℝ) ≤ 1 / 4) :
    1 / (2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ))) ≤
      2516582400000 / (29845105 * (a : ℝ)) := by
  have hsin_mono : Real.sin (Real.pi * (a : ℝ) / 524288) ≤ Real.sin (Real.pi * (m : ℝ) / 524288) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have : (0 : ℝ) ≤ Real.pi * (a : ℝ) / 524288 := by positivity
      linarith [Real.pi_pos]
    · have : (m : ℝ) ≤ 262144 := by exact_mod_cast hmH
      linarith [Real.pi_pos]
    · have : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham
      gcongr
  have hsin_a : (95 / 96 : ℝ) * (Real.pi * (a : ℝ) / 524288) ≤ Real.sin (Real.pi * (a : ℝ) / 524288) :=
    sin_ge_95_96_mul (by positivity) ha_small
  have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha0
  have hlo : (29845105 * (a : ℝ)) / 2516582400000 ≤ 2 * Real.sin (Real.pi * (m : ℝ) / 524288) := by
    have h1 : (29845105 * (a : ℝ)) / 2516582400000 =
        2 * ((95 / 96 : ℝ) * ((314159 / 100000 : ℝ) * (a : ℝ) / 524288)) := by ring
    rw [h1]
    have h2 : (314159 / 100000 : ℝ) * (a : ℝ) / 524288 ≤ Real.pi * (a : ℝ) / 524288 := by gcongr
    nlinarith
  have hlo_pos : 0 < (29845105 * (a : ℝ)) / 2516582400000 := by positivity
  have hdiv := one_div_le_one_div_of_le hlo_pos hlo
  refine hdiv.trans (le_of_eq ?_)
  field_simp

theorem norm_threeShell_le_seven_term {m : ℕ} (hm0 : 0 < m) (hmH : m ≤ 262144)
    {S_inv P0_hi : ℝ} (hS : 1 / (2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ))) ≤ S_inv)
    (hP0_68 : ‖shellGenPoly 68225 0 (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)‖ ≤ P0_hi)
    (hP0_49 : ‖shellGenPoly 49152 0 (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)‖ ≤ P0_hi)
    (hP0_46 : ‖shellGenPoly 46580 0 (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)‖ ≤ P0_hi) :
    ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m‖ +
    ‖shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m‖ +
    ‖shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m‖ ≤
      ((List.range 7).map (fun d =>
        ((cCollapsedHi.getD d 0 : ℝ) / (10 : ℝ) ^ 10) * S_inv ^ (d + 1) * P0_hi ^ (40 - d))).sum := by
  have hmM : m < 524288 := by omega
  have hP0_nn : 0 ≤ P0_hi := (norm_nonneg _).trans hP0_68
  have hsin_pos : 0 < 2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ)) := by
    have h1 : 0 < Real.pi * (m : ℝ) / (524288 : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0; positivity
    have h2 : Real.pi * (m : ℝ) / (524288 : ℝ) < Real.pi := by
      have : (m : ℝ) < (524288 : ℝ) := by exact_mod_cast hmM
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 524288)]; nlinarith [Real.pi_pos]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hS_nn : 0 ≤ S_inv := (div_nonneg (by norm_num) hsin_pos.le).trans hS
  set Pe_hi : ℕ → ℝ := fun e =>
    if 1 ≤ e ∧ e ≤ 12 then ((vHiNum e : ℝ) / (10 : ℝ) ^ 15) * S_inv
    else ‖shellGenPoly 68225 e (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)‖ +
      ‖shellGenPoly 49152 e (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)‖ +
      ‖shellGenPoly 46580 e (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)‖
  have hPe_nn : ∀ e, 0 ≤ Pe_hi e := fun e => by
    dsimp only [Pe_hi]; split_ifs
    · positivity
    · exact add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hPe_bd : ∀ C, 0 < C → C = 68225 ∨ C = 49152 ∨ C = 46580 → ∀ e,
      ‖shellGenPoly C e (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)‖ ≤ Pe_hi e := by
    intro C hC hCs e
    dsimp only [Pe_hi]; split_ifs with he
    · have h1 := norm_shellGenPoly_tv_le hC he.1 he.2 hm0 hmM
      have h2 : ((vHiNum e : ℝ) / (10 : ℝ) ^ 15) / (2 * Real.sin (Real.pi * (m : ℝ) / 524288)) =
          ((vHiNum e : ℝ) / (10 : ℝ) ^ 15) * (1 / (2 * Real.sin (Real.pi * (m : ℝ) / 524288))) := by ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hS (by positivity))
    · rcases hCs with rfl | rfl | rfl <;> linarith [norm_nonneg (shellGenPoly 68225 e (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)),
        norm_nonneg (shellGenPoly 49152 e (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)),
        norm_nonneg (shellGenPoly 46580 e (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m))]
  set Q_hi : ℕ → ℕ → ℝ := fun s k =>
    if k < 13 then (qNumHi s k : ℝ) * S_inv
    else ‖radialDFTWeight 524288 (1 / 4000) 0 89197 k m‖ +
      ‖radialDFTWeight 524288 (1 / 4000) 89197 95599 k m‖ +
      ‖radialDFTWeight 524288 (1 / 4000) 95599 98264 k m‖
  have hQ_nn : ∀ s k, 0 ≤ Q_hi s k := fun s k => by
    dsimp only [Q_hi]; split_ifs
    · positivity
    · exact add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hQ0 : ∀ k, ‖radialDFTWeight 524288 (1 / 4000) 0 89197 k m‖ ≤ Q_hi 0 k := fun k => by
    dsimp only [Q_hi]; split_ifs with hk
    · have h := norm_radialDFTWeight_abel_shell0 hk hm0 hmM
      rw [div_eq_mul_one_div] at h
      exact h.trans (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
    · linarith [norm_nonneg (radialDFTWeight 524288 (1 / 4000) 89197 95599 k m),
        norm_nonneg (radialDFTWeight 524288 (1 / 4000) 95599 98264 k m)]
  have hQ1 : ∀ k, ‖radialDFTWeight 524288 (1 / 4000) 89197 95599 k m‖ ≤ Q_hi 1 k := fun k => by
    dsimp only [Q_hi]; split_ifs with hk
    · have h := norm_radialDFTWeight_abel_shell1 hk hm0 hmM
      rw [div_eq_mul_one_div] at h
      exact h.trans (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
    · linarith [norm_nonneg (radialDFTWeight 524288 (1 / 4000) 0 89197 k m),
        norm_nonneg (radialDFTWeight 524288 (1 / 4000) 95599 98264 k m)]
  have hQ2 : ∀ k, ‖radialDFTWeight 524288 (1 / 4000) 95599 98264 k m‖ ≤ Q_hi 2 k := fun k => by
    dsimp only [Q_hi]; split_ifs with hk
    · have h := norm_radialDFTWeight_abel_shell2 hk hm0 hmM
      rw [div_eq_mul_one_div] at h
      exact h.trans (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
    · linarith [norm_nonneg (radialDFTWeight 524288 (1 / 4000) 0 89197 k m),
        norm_nonneg (radialDFTWeight 524288 (1 / 4000) 89197 95599 k m)]
  have hs0 := norm_shellFreqTerm_le_of_P0_tight hP0_68 hPe_nn (hPe_bd 68225 (by omega) (Or.inl rfl)) (hQ_nn 0) hQ0
  have hs1 := norm_shellFreqTerm_le_of_P0_tight hP0_49 hPe_nn (hPe_bd 49152 (by omega) (Or.inr (Or.inl rfl))) (hQ_nn 1) hQ1
  have hs2 := norm_shellFreqTerm_le_of_P0_tight hP0_46 hPe_nn (hPe_bd 46580 (by omega) (Or.inr (Or.inr rfl))) (hQ_nn 2) hQ2
  -- Rewrite each entry in terms of entryCollapsedNum
  have hentry_eq : ∀ s, ∀ entry ∈ mergedTrialTuplesLit,
      ((List.range 13).map (fun k => |(entry.2.getD k 0 : ℝ)| * Q_hi s k)).sum *
      (entry.1.map Pe_hi).prod * P0_hi ^ (40 - entry.1.length) =
      ((entryCollapsedNum s entry : ℝ) / (10 : ℝ) ^ (15 * entry.1.length)) *
      S_inv ^ (entry.1.length + 1) * P0_hi ^ (40 - entry.1.length) := by
    intro s entry hentry
    have hv := List.all_eq_true.mp mergedTrialTuplesLit_e_bounds entry hentry
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    have hq : ((List.range 13).map (fun k => |(entry.2.getD k 0 : ℝ)| * Q_hi s k)).sum =
        (((List.range 13).map (fun k => (entry.2.getD k 0).natAbs * qNumHi s k)).sum : ℝ) * S_inv := by
      have hmap : ∀ L : List ℕ, (∀ k ∈ L, k < 13) →
          (L.map (fun k => |(entry.2.getD k 0 : ℝ)| * Q_hi s k)).sum =
          ((L.map (fun k => (entry.2.getD k 0).natAbs * qNumHi s k)).sum : ℝ) * S_inv := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons k ks ih =>
            intro hL
            have hk : k < 13 := hL k (by simp)
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih (fun x hx => hL x (by simp [hx]))]
            dsimp only [Q_hi]; simp only [hk, ↓reduceIte]
            have habs : |(entry.2.getD k 0 : ℝ)| = ((entry.2.getD k 0).natAbs : ℝ) := by
              exact_mod_cast Int.cast_abs (entry.2.getD k 0) |>.symm ▸ by simp [Int.abs_eq_natAbs]
            rw [habs]; push_cast; ring
      exact hmap (List.range 13) (fun k hk => List.mem_range.mp hk)
    have hp : (entry.1.map Pe_hi).prod =
        (((entry.1.map vHiNum).prod : ℝ) / (10 : ℝ) ^ (15 * entry.1.length)) * S_inv ^ entry.1.length := by
      have hprod : ∀ L : List ℕ, (∀ e ∈ L, 1 ≤ e ∧ e ≤ 12) →
          (L.map Pe_hi).prod = (((L.map vHiNum).prod : ℝ) / (10 : ℝ) ^ (15 * L.length)) * S_inv ^ L.length := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons e es ih =>
            intro hL
            have he : 1 ≤ e ∧ e ≤ 12 := hL e (by simp)
            simp only [List.map_cons, List.prod_cons, List.length_cons,
              ih (fun x hx => hL x (by simp [hx]))]
            dsimp only [Pe_hi]; simp only [he, and_self, ↓reduceIte]
            rw [Nat.mul_succ, pow_add, pow_succ]
            push_cast; ring
      exact hprod entry.1 (fun e he => hv.2 e he)
    rw [hq, hp]; unfold entryCollapsedNum
    push_cast; rw [pow_succ]; ring
  -- Group by entry.1.length in 0..6
  have hgroup : ∀ (s : ℕ),
      (mergedTrialTuplesLit.map (fun entry =>
        ((List.range 13).map (fun k => |(entry.2.getD k 0 : ℝ)| * Q_hi s k)).sum *
        (entry.1.map Pe_hi).prod * P0_hi ^ (40 - entry.1.length))).sum =
      ((List.range 7).map (fun d =>
        ((((mergedTrialTuplesLit.filter (fun e => decide (e.1.length = d))).map
          (entryCollapsedNum s)).sum : ℝ) / (10 : ℝ) ^ (15 * d)) *
        S_inv ^ (d + 1) * P0_hi ^ (40 - d))).sum := by
    intro s
    have hcongr : (mergedTrialTuplesLit.map (fun entry =>
        ((List.range 13).map (fun k => |(entry.2.getD k 0 : ℝ)| * Q_hi s k)).sum *
        (entry.1.map Pe_hi).prod * P0_hi ^ (40 - entry.1.length))).sum =
      (mergedTrialTuplesLit.map (fun entry =>
        ((entryCollapsedNum s entry : ℝ) / (10 : ℝ) ^ (15 * entry.1.length)) *
        S_inv ^ (entry.1.length + 1) * P0_hi ^ (40 - entry.1.length))).sum :=
      congrArg List.sum (List.map_congr_left (fun e he => hentry_eq s e he))
    rw [hcongr]
    have hpart : ∀ (L : List (List ℕ × List ℤ)), (∀ e ∈ L, e.1.length < 7) →
        (L.map (fun entry =>
          ((entryCollapsedNum s entry : ℝ) / (10 : ℝ) ^ (15 * entry.1.length)) *
          S_inv ^ (entry.1.length + 1) * P0_hi ^ (40 - entry.1.length))).sum =
        ((List.range 7).map (fun d =>
          ((((L.filter (fun e => decide (e.1.length = d))).map (entryCollapsedNum s)).sum : ℝ) /
            (10 : ℝ) ^ (15 * d)) * S_inv ^ (d + 1) * P0_hi ^ (40 - d))).sum := by
      intro L
      induction L with
      | nil => intro _; simp [List.range_succ]
      | cons x xs ih =>
          intro hL
          have hx : x.1.length < 7 := hL x (by simp)
          simp only [List.map_cons, List.sum_cons, ih (fun y hy => hL y (by simp [hy]))]
          have hstep : ∀ (ds : List ℕ),
              ((ds.map (fun d =>
                (((((x :: xs).filter (fun e => decide (e.1.length = d))).map (entryCollapsedNum s)).sum : ℝ) /
                  (10 : ℝ) ^ (15 * d)) * S_inv ^ (d + 1) * P0_hi ^ (40 - d))).sum) -
              ((ds.map (fun d =>
                ((((xs.filter (fun e => decide (e.1.length = d))).map (entryCollapsedNum s)).sum : ℝ) /
                  (10 : ℝ) ^ (15 * d)) * S_inv ^ (d + 1) * P0_hi ^ (40 - d))).sum) =
              ((ds.map (fun d => if x.1.length = d then
                ((entryCollapsedNum s x : ℝ) / (10 : ℝ) ^ (15 * d)) * S_inv ^ (d + 1) * P0_hi ^ (40 - d)
                else 0)).sum) := by
            intro ds
            induction ds with
            | nil => simp
            | cons d rest ihr =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons]
                split_ifs with h1
                · simp only [decide_eq_true_eq] at h1
                  have h1' : decide (x.1.length = d) = true := decide_eq_true h1
                  simp only [h1', ↓reduceIte, List.map_cons, List.sum_cons, Nat.cast_add]
                  linarith
                · have h1' : decide (x.1.length = d) = false := decide_eq_false h1
                  simp only [h1', Bool.false_eq_true, ↓reduceIte]
                  linarith
          have hr7 := hstep (List.range 7)
          have hind : ((List.range 7).map (fun d => if x.1.length = d then
              ((entryCollapsedNum s x : ℝ) / (10 : ℝ) ^ (15 * d)) * S_inv ^ (d + 1) * P0_hi ^ (40 - d)
              else 0)).sum =
              ((entryCollapsedNum s x : ℝ) / (10 : ℝ) ^ (15 * x.1.length)) *
              S_inv ^ (x.1.length + 1) * P0_hi ^ (40 - x.1.length) := by
            have hcases : x.1.length = 0 ∨ x.1.length = 1 ∨ x.1.length = 2 ∨ x.1.length = 3 ∨
                x.1.length = 4 ∨ x.1.length = 5 ∨ x.1.length = 6 := by omega
            rcases hcases with h | h | h | h | h | h | h <;>
              simp [h, List.range_succ]
          linarith
    exact hpart mergedTrialTuplesLit (fun e he => by
      have hv := List.all_eq_true.mp mergedTrialTuplesLit_e_bounds e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; omega)
  have htot : ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m‖ +
      ‖shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m‖ +
      ‖shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m‖ ≤
      ((List.range 7).map (fun d =>
        ((collapsedNumForLen d : ℝ) / ((10 : ℝ) ^ 20 * (10 : ℝ) ^ (15 * d))) *
          S_inv ^ (d + 1) * P0_hi ^ (40 - d))).sum := by
    have hsum3 := add_le_add (add_le_add hs0 hs1) hs2
    rw [hgroup 0, hgroup 1, hgroup 2] at hsum3
    refine hsum3.trans (le_of_eq ?_)
    have h1e20 : (100000000000000000000 : ℝ) = (10 : ℝ) ^ 20 := by norm_num
    rw [h1e20]
    simp only [collapsedNumForLen, List.foldl_cons, List.foldl_nil, zero_add,
      List.range_succ, List.range_zero, List.append_nil, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
      Nat.cast_add]
    ring
  refine htot.trans ?_
  have hle_list : ∀ ds : List ℕ, (∀ d ∈ ds, d < 7) →
      (ds.map (fun d =>
        ((collapsedNumForLen d : ℝ) / ((10 : ℝ) ^ 20 * (10 : ℝ) ^ (15 * d))) *
          S_inv ^ (d + 1) * P0_hi ^ (40 - d))).sum ≤
      (ds.map (fun d =>
        ((cCollapsedHi.getD d 0 : ℝ) / (10 : ℝ) ^ 10) *
          S_inv ^ (d + 1) * P0_hi ^ (40 - d))).sum := by
    intro ds
    induction ds with
    | nil => intro _; simp
    | cons d rest ih =>
        intro hds
        have hd : d < 7 := hds d (by simp)
        simp only [List.map_cons, List.sum_cons]
        refine add_le_add ?_ (ih (fun x hx => hds x (by simp [hx])))
        have hchk := List.all_eq_true.mp cCollapsedHi_check d (List.mem_range.mpr hd)
        simp only [decide_eq_true_eq] at hchk
        have hchk_r : (collapsedNumForLen d : ℝ) ≤
            (cCollapsedHi.getD d 0 : ℝ) * (10 : ℝ) ^ (10 + 15 * d) := by exact_mod_cast hchk
        have hcoef : (collapsedNumForLen d : ℝ) / ((10 : ℝ) ^ 20 * (10 : ℝ) ^ (15 * d)) ≤
            (cCollapsedHi.getD d 0 : ℝ) / (10 : ℝ) ^ 10 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow : (10 : ℝ) ^ (10 + 15 * d) * (10 : ℝ) ^ 10 =
              (10 : ℝ) ^ 20 * (10 : ℝ) ^ (15 * d) := by
            rw [pow_add]; ring
          nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by positivity]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hS_nn _)) (pow_nonneg hP0_nn _)
  exact hle_list (List.range 7) (fun d hd => List.mem_range.mp hd)

/-!
### Section 4: Region 2 `[240, 900)` Bound
-/

def reg2Slice1 : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ) :=
[
  (240, 241, 240, 0, 44399301689219066053, 11159, 35134),
  (241, 242, 241, 0, 44292172688663145228, 11133, 34989),
  (242, 243, 242, 0, 44185014522331396800, 11106, 34844),
  (243, 244, 243, 0, 44077943643248618493, 11079, 34701),
  (244, 245, 244, 0, 43971090787239834480, 11052, 34558),
  (245, 246, 245, 0, 43864595787947429697, 11026, 34417),
  (246, 247, 246, 0, 43758602086614189656, 10999, 34278),
  (247, 248, 247, 0, 43653251145229231869, 10973, 34139),
  (248, 249, 248, 0, 43548676974461426640, 10947, 34001),
  (249, 250, 249, 0, 43445000982676332981, 10921, 33865),
  (250, 251, 250, 0, 43342327339373845016, 10895, 33729),
  (251, 252, 251, 0, 43240739026028984955, 10870, 33595),
  (252, 253, 252, 0, 43140294720308752905, 10845, 33461),
  (253, 254, 253, 0, 43041026627003721742, 10820, 33329),
  (254, 255, 254, 0, 42942939332037784412, 10795, 33198),
  (255, 256, 255, 0, 42846009716088134875, 10771, 33068),
  (256, 257, 256, 0, 42750187923279951582, 10747, 32939),
  (257, 258, 257, 0, 42655399339793843623, 10723, 32810),
  (258, 259, 258, 0, 42561547498692063666, 10700, 32683),
  (259, 260, 259, 0, 42468517792379501234, 10677, 32557),
  (260, 261, 260, 0, 42376181844235693805, 10654, 32432),
  (261, 262, 261, 0, 42284402367211237765, 10631, 32308),
  (262, 263, 262, 0, 42193038320415651679, 10608, 32184),
  (263, 264, 263, 0, 42101950165459242838, 10585, 32062),
  (264, 265, 264, 0, 42011005022751498049, 10562, 31940),
  (265, 266, 265, 0, 41920081533992068090, 10540, 31820)
]

def reg2Slice2 : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ) :=
[
  (266, 267, 266, 0, 41829074250316946808, 10517, 31700),
  (267, 268, 267, 0, 41737897385326506579, 10494, 31582),
  (268, 269, 268, 0, 41646487797655181188, 10471, 31464),
  (269, 270, 269, 0, 41554807097808300634, 10448, 31347),
  (270, 272, 270, 1, 41462842807530354324, 10965, 31231),
  (272, 274, 272, 1, 41278143171798458666, 10919, 31001),
  (274, 276, 274, 1, 41092789739959319888, 10873, 30775),
  (276, 278, 276, 1, 40907511670124828848, 10826, 30552),
  (278, 280, 278, 1, 40723249860229388686, 10780, 30332),
  (280, 282, 280, 1, 40541010337080705959, 10735, 30115),
  (282, 284, 282, 1, 40361709778097689432, 10690, 29902),
  (284, 286, 284, 1, 40186036353403134413, 10646, 29691),
  (286, 288, 286, 1, 40014346613075322822, 10603, 29484),
  (288, 290, 288, 1, 39846613537090987862, 10561, 29279),
  (290, 292, 290, 1, 39682432959421384990, 10520, 29077),
  (292, 294, 292, 1, 39521086618759958557, 10480, 28878),
  (294, 296, 294, 1, 39361651510169373936, 10440, 28681),
  (296, 298, 296, 1, 39203138370948793323, 10400, 28487),
  (298, 300, 298, 1, 39044638061159738677, 10361, 28296),
  (300, 302, 300, 1, 38885453832516137529, 10321, 28108),
  (302, 304, 302, 1, 38725200011530526325, 10281, 27922),
  (304, 306, 304, 1, 38563852955693681012, 10240, 27738),
  (306, 308, 306, 1, 38401747410869230703, 10200, 27557),
  (308, 310, 308, 1, 38239519524311308409, 10159, 27378),
  (310, 312, 310, 1, 38078005599963246091, 10119, 27201),
  (312, 314, 312, 1, 37918112129973321791, 10079, 27027)
]

def reg2Slice3 : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ) :=
[
  (314, 316, 314, 1, 37760676784509852473, 10040, 26854),
  (316, 318, 316, 1, 37606341271114795396, 10001, 26685),
  (318, 320, 318, 1, 37455455067963094549, 9963, 26517),
  (320, 322, 320, 1, 37308024239414547015, 9927, 26351),
  (322, 324, 322, 1, 37163712577586827522, 9890, 26187),
  (324, 326, 324, 1, 37021894273678067387, 9855, 26026),
  (326, 328, 326, 1, 36881749492740672910, 9820, 25866),
  (328, 330, 328, 1, 36742387846548865305, 9785, 25708),
  (330, 334, 331, 2, 36533048647532249891, 10273, 25552),
  (334, 338, 335, 2, 36250721398327946061, 10202, 25246),
  (338, 342, 339, 2, 35964694619251395191, 10131, 24948),
  (342, 346, 343, 2, 35679193715006427241, 10059, 24656),
  (346, 350, 347, 2, 35400436161218261679, 9990, 24371),
  (350, 354, 351, 2, 35132961351851944151, 9923, 24092),
  (354, 358, 355, 2, 34877002636939352827, 9859, 23820),
  (358, 362, 359, 2, 34628397612367442141, 9797, 23554),
  (362, 366, 363, 2, 34381033546783391364, 9735, 23294),
  (366, 370, 367, 2, 34130357297203352253, 9672, 23039),
  (370, 374, 371, 2, 33875908413489796179, 9608, 22790),
  (374, 378, 375, 2, 33621450631339662261, 9545, 22546),
  (378, 382, 379, 2, 33372678662664716249, 9483, 22308),
  (382, 386, 383, 2, 33133859730025022903, 9423, 22074),
  (386, 390, 387, 2, 32905361409274426246, 9366, 21845),
  (390, 394, 391, 2, 32683478921689663355, 9310, 21621),
  (394, 398, 395, 2, 32462616277054902555, 9255, 21402),
  (398, 402, 399, 2, 32238509652469558739, 9199, 21187)
]

def reg2Slice4 : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ) :=
[
  (402, 406, 403, 2, 32010615295076824620, 9142, 20976),
  (406, 410, 407, 2, 31782312803348835826, 9085, 20769),
  (410, 418, 413, 4, 31450317870768457774, 10082, 20567),
  (418, 426, 421, 4, 31038930175273263218, 9979, 20173),
  (426, 434, 429, 4, 30641087566379956001, 9880, 19794),
  (434, 442, 437, 4, 30231233726617806046, 9777, 19429),
  (442, 450, 445, 4, 29828468022079324840, 9677, 19078),
  (450, 458, 453, 4, 29456875037918254672, 9584, 18739),
  (458, 466, 461, 4, 29097528496515814627, 9494, 18411),
  (466, 474, 469, 4, 28726324939287813061, 9401, 18095),
  (474, 482, 477, 4, 28360649883367849563, 9310, 17790),
  (482, 490, 485, 4, 28023351995323536554, 9225, 17495),
  (490, 498, 493, 4, 27697220103270133962, 9144, 17209),
  (498, 506, 501, 4, 27359441856369475466, 9059, 16933),
  (506, 514, 509, 4, 27025927752759893255, 8976, 16665),
  (514, 522, 517, 4, 26718410009542537526, 8899, 16405),
  (522, 530, 525, 4, 26421148983700634425, 8825, 16154),
  (530, 538, 533, 4, 26112487711129555354, 8748, 15910),
  (538, 546, 541, 4, 25807056732590129648, 8671, 15674),
  (546, 554, 549, 4, 25525571257528939161, 8601, 15444),
  (554, 562, 557, 4, 25253566514503324733, 8533, 15221),
  (562, 570, 565, 4, 24970428507540896279, 8462, 15004),
  (570, 581, 575, 5, 24622848882945178232, 8915, 14794),
  (581, 592, 586, 5, 24275710737737040343, 8828, 14514),
  (592, 603, 597, 5, 23920663248312561212, 8740, 14244),
  (603, 614, 608, 5, 23569835076555095062, 8652, 13984)
]

def reg2Slice5 : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ) :=
[
  (614, 625, 619, 5, 23251428318970782599, 8572, 13734),
  (625, 636, 630, 5, 22922007520815806177, 8490, 13492),
  (636, 647, 641, 5, 22600337911012244181, 8410, 13259),
  (647, 658, 652, 5, 22306941967697855211, 8336, 13033),
  (658, 669, 663, 5, 22000416507034963067, 8260, 12815),
  (669, 680, 674, 5, 21704920926287548713, 8186, 12605),
  (680, 691, 685, 5, 21433353330546372793, 8118, 12401),
  (691, 702, 696, 5, 21147459301527636420, 8046, 12203),
  (702, 713, 707, 5, 20875514362988223947, 7978, 12012),
  (713, 724, 718, 5, 20623049382450716756, 7915, 11827),
  (724, 735, 729, 5, 20355900759580487004, 7848, 11647),
  (735, 746, 740, 5, 20105175517879839061, 7786, 11473),
  (746, 757, 751, 5, 19869479931238546156, 7727, 11304),
  (757, 768, 762, 5, 19619497481555666920, 7664, 11139),
  (768, 779, 773, 5, 19387903526046745975, 7606, 10980),
  (779, 790, 784, 5, 19166987059252018356, 7551, 10825),
  (790, 801, 795, 5, 18932840334119544207, 7493, 10674),
  (801, 812, 806, 5, 18718495105250479427, 7439, 10528),
  (812, 823, 817, 5, 18510671048067412562, 7387, 10385),
  (823, 834, 828, 5, 18291232925659120411, 7332, 10246),
  (834, 845, 839, 5, 18092435740183683329, 7283, 10111),
  (845, 856, 850, 5, 17896291547577657942, 7234, 9979),
  (856, 867, 861, 5, 17690605129633240428, 7182, 9851),
  (867, 878, 872, 5, 17505825800300679142, 7136, 9726),
  (878, 889, 883, 5, 17320204363196679154, 7090, 9604),
  (889, 900, 894, 5, 17127462261086950217, 7041, 9485)
]

def reg2Intervals : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ) :=
  reg2Slice1 ++ reg2Slice2 ++ reg2Slice3 ++ reg2Slice4 ++ reg2Slice5

def checkReg2Entry (e : ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ) : Bool :=
  let (a, b, m0, R, B, p0_n, inv_s_n) := e
  checkP0MidNorm m0 B &&
  decide (0 < a ∧ a < b ∧ b ≤ 900 ∧ a ≤ m0 ∧ m0 < b ∧ m0 - a ≤ R ∧ b - 1 - m0 ≤ R ∧
    (B + 236000000000000000 + 2160000000000000000 * (R : ℤ)) * 100000 ≤ (p0_n : ℤ) * 4 * iScale2 ∧
    251658240000000 ≤ inv_s_n * 29845105 * a)

private lemma reg2Slice1_ok : reg2Slice1.all checkReg2Entry = true := by decide +kernel
private lemma reg2Slice2_ok : reg2Slice2.all checkReg2Entry = true := by decide +kernel
private lemma reg2Slice3_ok : reg2Slice3.all checkReg2Entry = true := by decide +kernel
private lemma reg2Slice4_ok : reg2Slice4.all checkReg2Entry = true := by decide +kernel
private lemma reg2Slice5_ok : reg2Slice5.all checkReg2Entry = true := by decide +kernel

def reg2EntryBoundNat (e : ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ) : ℕ :=
  let (a, b, _, _, _, p0_n, inv_s_n) := e
  2 * (b - a) * ((List.range 7).map (fun d =>
    cCollapsedHi.getD d 0 * inv_s_n ^ (d + 1) * p0_n ^ (40 - d) * 10 ^ (3 * d))).sum

private lemma reg2_sum_ok :
    (reg2Intervals.map reg2EntryBoundNat).sum ≤ 22 * 10 ^ 193 := by
  decide

private lemma reg2_chain_ok :
    (reg2Intervals.head?.map Prod.fst = some 240) ∧
    (reg2Intervals.getLast?.map (fun e => e.2.1) = some 900) ∧
    (reg2Intervals.zip reg2Intervals.tail).all (fun p => decide (p.1.2.1 = p.2.1)) = true := by
  decide

private lemma reg2_entry_bound (e : ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ)
    (hok : checkReg2Entry e = true) :
    |∑ m ∈ Finset.Ico e.1 e.2.1, threeShellFreqRe m| ≤
      (reg2EntryBoundNat e : ℝ) / (10 : ℝ) ^ 212 := by
  rcases e with ⟨a, b, m0, R, B, p0_n, inv_s_n⟩
  unfold checkReg2Entry at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hp0chk, ha0, hab, hb900, ham0, hm0b, hR1, hR2, hp0_ineq, hinv_ineq⟩
  have htri : |∑ m ∈ Finset.Ico a b, threeShellFreqRe m| ≤
      ∑ m ∈ Finset.Ico a b, |threeShellFreqRe m| := Finset.abs_sum_le_sum_abs _ _
  refine htri.trans ?_
  have hterm : ∀ m ∈ Finset.Ico a b,
      |threeShellFreqRe m| ≤
        2 * ((List.range 7).map (fun d =>
          ((cCollapsedHi.getD d 0 : ℝ) / (10 : ℝ) ^ 10) *
            ((inv_s_n : ℝ) / 100) ^ (d + 1) * ((p0_n : ℝ) / 100000) ^ (40 - d))).sum := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm0 : 0 < m := by omega
    have hmH : m ≤ 262144 := by omega
    unfold threeShellFreqRe
    simp only [show m ≠ 0 by omega, ↓reduceIte]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hre : |(shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m +
        shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m +
        shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m).re| ≤
        ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m‖ +
        ‖shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m‖ +
        ‖shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m‖ := by
      calc _ ≤ ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m +
            shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m +
            shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m‖ := Complex.abs_re_le_norm _
        _ ≤ ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m +
            shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m‖ +
            ‖shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_right (norm_add_le _ _) _
    refine hre.trans ?_
    have ha_small : Real.pi * (a : ℝ) / (524288 : ℝ) ≤ 1 / 4 := by
      have hpi : Real.pi ≤ 4 := by have := Real.pi_lt_four; linarith
      have ha900 : (a : ℝ) ≤ 900 := by exact_mod_cast (by omega : a ≤ 900)
      nlinarith
    have hS : 1 / (2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ))) ≤ (inv_s_n : ℝ) / 100 := by
      refine (inv_two_sin_le ha0 hm.1 hmH ha_small).trans ?_
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha0
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 100)]
      have hinv_r : (251658240000000 : ℝ) ≤ (inv_s_n : ℝ) * 29845105 * (a : ℝ) := by exact_mod_cast hinv_ineq
      linarith
    have hR_abs : ∀ k, a ≤ k → k < b → |(k : ℝ) - (m0 : ℝ)| ≤ (R : ℝ) := by
      intro k hk1 hk2
      rw [abs_le]; constructor
      · have : (m0 : ℝ) - (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : m0 - k ≤ R)
        linarith
      · have : (k : ℝ) - (m0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : k - m0 ≤ R)
        linarith
    have hp0_le_rat : (B : ℝ) / (4 * (iScale2 : ℝ)) + 59 / 100000 + (54 / 10000 : ℝ) * (R : ℝ) ≤
        (p0_n : ℝ) / 100000 := by
      have hsc : (0 : ℝ) < (iScale2 : ℝ) := by unfold iScale2; positivity
      have h_r : ((B : ℝ) + 236000000000000000 + 2160000000000000000 * (R : ℝ)) * 100000 ≤
          (p0_n : ℝ) * 4 * (iScale2 : ℝ) := by exact_mod_cast hp0_ineq
      have hsc_val : (iScale2 : ℝ) = 100000000000000000000 := by unfold iScale2; norm_num
      rw [hsc_val] at h_r ⊢
      linarith
    have hP0_68 := (norm_P0_le_on_Ico (C := 68225) (by omega) hR_abs hp0chk (Finset.mem_Ico.mpr hm)).trans hp0_le_rat
    have hP0_49 := (norm_P0_le_on_Ico (C := 49152) (by omega) hR_abs hp0chk (Finset.mem_Ico.mpr hm)).trans hp0_le_rat
    have hP0_46 := (norm_P0_le_on_Ico (C := 46580) (by omega) hR_abs hp0chk (Finset.mem_Ico.mpr hm)).trans hp0_le_rat
    exact norm_threeShell_le_seven_term hm0 hmH hS hP0_68 hP0_49 hP0_46
  have hsum_le : ∑ m ∈ Finset.Ico a b, |threeShellFreqRe m| ≤
      ((b - a : ℕ) : ℝ) * (2 * ((List.range 7).map (fun d =>
        ((cCollapsedHi.getD d 0 : ℝ) / (10 : ℝ) ^ 10) *
          ((inv_s_n : ℝ) / 100) ^ (d + 1) * ((p0_n : ℝ) / 100000) ^ (40 - d))).sum) := by
    have h := Finset.sum_le_sum hterm
    simpa only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using h
  refine hsum_le.trans (le_of_eq ?_)
  unfold reg2EntryBoundNat
  dsimp only
  simp only [List.range_succ, List.range_zero, List.append_nil, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  push_cast
  ring

private lemma sum_Ico_chain (f : ℕ → ℝ) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ)) (start stop : ℕ),
      L.head?.map Prod.fst = some start →
      L.getLast?.map (fun e => e.2.1) = some stop →
      (L.zip L.tail).all (fun p => decide (p.1.2.1 = p.2.1)) = true →
      (∀ e ∈ L, e.1 ≤ e.2.1) →
      ∑ m ∈ Finset.Ico start stop, f m =
        (L.map (fun e => ∑ m ∈ Finset.Ico e.1 e.2.1, f m)).sum
  | [], _, _, hhead, _, _, _ => by simp at hhead
  | [e], start, stop, hhead, hlast, _, _ => by
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
      subst hhead; subst hlast
      simp
  | e1 :: e2 :: rest, start, stop, hhead, hlast, hchain, hord => by
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
      subst hhead
      have he12 : e1.2.1 = e2.1 := by
        simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
          decide_eq_true_eq] at hchain
        exact hchain.1
      have hchain_tail : ((e2 :: rest).zip (e2 :: rest).tail).all
          (fun p => decide (p.1.2.1 = p.2.1)) = true := by
        simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hchain
        exact hchain.2
      have hlast_tail : (e2 :: rest).getLast?.map (fun e => e.2.1) = some stop := by
        simpa [List.getLast?_cons_cons] using hlast
      have hih := sum_Ico_chain f (e2 :: rest) e2.1 stop rfl hlast_tail hchain_tail
        (fun e he => hord e (by simp [he]))
      have hle_chain : ∀ (M : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ)) (a b : ℕ),
          M.head?.map Prod.fst = some a → M.getLast?.map (fun e => e.2.1) = some b →
          (M.zip M.tail).all (fun p => decide (p.1.2.1 = p.2.1)) = true →
          (∀ e ∈ M, e.1 ≤ e.2.1) → a ≤ b := by
        intro M
        induction M with
        | nil => intro _ _ hh; simp at hh
        | cons x xs ixm =>
            cases xs with
            | nil =>
                intro a b hh hl _ ho
                simp at hh hl; subst hh; subst hl; exact ho x (by simp)
            | cons y ys =>
                intro a b hh hl hc ho
                simp at hh; subst hh
                simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
                  decide_eq_true_eq] at hc
                have hxy : x.1 ≤ y.1 := by have := ho x (by simp); omega
                have hyb : y.1 ≤ b := ixm y.1 b rfl (by simpa [List.getLast?_cons_cons] using hl)
                  hc.2 (fun z hz => ho z (by simp [hz]))
                omega
      have he2stop : e2.1 ≤ stop := hle_chain (e2 :: rest) e2.1 stop rfl hlast_tail hchain_tail
        (fun e he => hord e (by simp [he]))
      have he1le : e1.1 ≤ e1.2.1 := hord e1 (by simp)
      rw [← Finset.sum_Ico_consecutive f he1le (by omega : e1.2.1 ≤ stop), he12, hih]
      simp [List.map_cons, List.sum_cons]

theorem region2_abs_le :
    |∑ m ∈ Finset.Ico 240 900, threeShellFreqRe m| ≤ (22 : ℝ) / (10 : ℝ) ^ 19 := by
  have hall : reg2Intervals.all checkReg2Entry = true := by
    unfold reg2Intervals
    simp only [List.all_append, reg2Slice1_ok, reg2Slice2_ok, reg2Slice3_ok,
      reg2Slice4_ok, reg2Slice5_ok, Bool.and_self]
  have hord : ∀ e ∈ reg2Intervals, e.1 ≤ e.2.1 := by
    intro e he
    have h := List.all_eq_true.mp hall e he
    unfold checkReg2Entry at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  have hchain := reg2_chain_ok
  rw [sum_Ico_chain threeShellFreqRe reg2Intervals 240 900 hchain.1 hchain.2.1 hchain.2.2 hord]
  have htri : ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ)),
      (∀ e ∈ L, checkReg2Entry e = true) →
      |(L.map (fun e => ∑ m ∈ Finset.Ico e.1 e.2.1, threeShellFreqRe m)).sum| ≤
        ((L.map reg2EntryBoundNat).sum : ℝ) / (10 : ℝ) ^ 212 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons e rest ih =>
        intro hL
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
        exact (abs_add_le _ _).trans (add_le_add
          (reg2_entry_bound e (hL e (by simp)))
          (ih (fun x hx => hL x (by simp [hx]))))
  refine (htri reg2Intervals (fun e he => List.all_eq_true.mp hall e he)).trans ?_
  have hsum_r : ((reg2Intervals.map reg2EntryBoundNat).sum : ℝ) ≤ 22 * (10 : ℝ) ^ 193 := by
    exact_mod_cast reg2_sum_ok
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : 22 * (10 : ℝ) ^ 193 * (10 : ℝ) ^ 19 = 22 * (10 : ℝ) ^ 212 := by
    rw [mul_assoc, ← pow_add]
  linarith

/-!
### Section 5: Region 3 `[900, 262144]` Bound
-/

private lemma w0_le_501 : ∀ C, normWeight C 0 ≤ 501 / 1000000 := by
  intro C
  refine (normWeight_le_vUb C 0).trans ?_
  unfold trialProfileValue trialCellMidpoint trialMesh cNorm
  norm_num

private lemma A_const_85_ok :
    (501 / 1000000 : ℝ) * ((2 * 262144 : ℕ) : ℝ) / ((95 / 96 : ℝ) * Real.pi) ≤ 85 := by
  have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  rw [div_le_iff₀ (by positivity)]
  push_cast; nlinarith

private lemma cut_pi_41722_ok :
    Real.pi * ((41722 - 1 : ℕ) : ℝ) / ((2 * 262144 : ℕ) : ℝ) ≤ 1 / 4 ∧
    (1 / 4 : ℝ) ≤ Real.pi * (41722 : ℝ) / ((2 * 262144 : ℕ) : ℝ) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hpi_hi : Real.pi ≤ 3141593 / 1000000 := by have := Real.pi_lt_d6; linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
  · rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith

private lemma reg3_Ctail_le :
    ((List.range 7).map (fun d =>
      ((cCollapsedHi.getD d 0 : ℝ) / (10 : ℝ) ^ 10) *
        (9370 / 100 : ℝ) ^ (d + 1) * (85 / 900 : ℝ) ^ (6 - d))).sum ≤
      5 * (10 : ℝ) ^ 11 := by
  simp only [cCollapsedHi, List.range_succ, List.range_zero, List.append_nil, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
    List.getD_eq_getElem?_getD]
  norm_num

private lemma reg3_P0_34_le :
    2 * ((85 : ℝ) ^ 34 * ((1 / (900 : ℝ)) ^ 34 + (1 / (33 : ℝ)) * (1 / (900 : ℝ)) ^ 33) +
      ((262144 - 41722 : ℕ) : ℝ) * ((501 / 1000000 : ℝ) / (23 / 100 : ℝ)) ^ 34) +
    ((501 / 1000000 : ℝ) / (23 / 100 : ℝ)) ^ 34 ≤ 1 / (10 : ℝ) ^ 33 := by
  norm_num

private lemma norm_P0_le_cap_of_ge_900 {C m : ℕ} (hC : 0 < C) (hm1 : 900 ≤ m) (hmH : m ≤ 262144) :
    ‖shellGenPoly C 0 (Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m)‖ ≤ 85 / 900 := by
  have hm0 : 0 < m := by omega
  have hmM : m < 524288 := by omega
  have h1 := norm_shellGenPoly_zero_abel_le (M := 524288) (C := C) (m := m)
    hC hm0 hmM (σ := 1 / 4000) (by norm_num)
  have hsin_ge : (95 / 96 : ℝ) * (Real.pi * (900 : ℝ) / 524288) ≤ Real.sin (Real.pi * (m : ℝ) / 524288) := by
    have hmono : Real.sin (Real.pi * (900 : ℝ) / 524288) ≤ Real.sin (Real.pi * (m : ℝ) / 524288) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_pos]
      · have : (m : ℝ) ≤ 262144 := by exact_mod_cast hmH
        linarith [Real.pi_pos]
      · have : (900 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        gcongr
    have hsmall : Real.pi * (900 : ℝ) / 524288 ≤ 1 / 4 := by
      have := Real.pi_lt_four; linarith
    exact (sin_ge_95_96_mul (by positivity) hsmall).trans hmono
  have hw0 := w0_le_501 C
  have hden_pos : 0 < (95 / 96 : ℝ) * (Real.pi * (900 : ℝ) / 524288) := by positivity
  have hle2 : normWeight C 0 / Real.sin (Real.pi * (m : ℝ) / 524288) ≤
      (501 / 1000000 : ℝ) / ((95 / 96 : ℝ) * (Real.pi * (900 : ℝ) / 524288)) :=
    div_le_div₀ (by norm_num) hw0 hden_pos hsin_ge
  refine h1.trans (hle2.trans ?_)
  have hrew : (501 / 1000000 : ℝ) / ((95 / 96 : ℝ) * (Real.pi * (900 : ℝ) / 524288)) =
      ((501 / 1000000 : ℝ) * ((2 * 262144 : ℕ) : ℝ) / ((95 / 96 : ℝ) * Real.pi)) / 900 := by
    push_cast; field_simp; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right A_const_85_ok (by norm_num)

theorem region3_abs_le :
    |∑ m ∈ Finset.Ico 900 262144, threeShellFreqRe m +
      (shellFreqTerm 524288 (1 / 4000) 0 89197 68225 262144 +
       shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 262144 +
       shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 262144).re| ≤
      (1 : ℝ) / (10 : ℝ) ^ 21 := by
  set z : ℕ → ℂ := fun m => Complex.exp (-((1 / 4000 : ℝ) : ℂ)) * rootOfUnity 524288 ^ m
  set P0max : ℕ → ℝ := fun m =>
    max (‖shellGenPoly 68225 0 (z m)‖) (max (‖shellGenPoly 49152 0 (z m)‖) (‖shellGenPoly 46580 0 (z m)‖))
  have hS900 : ∀ m, 900 ≤ m → m ≤ 262144 →
      1 / (2 * Real.sin (Real.pi * (m : ℝ) / (524288 : ℝ))) ≤ 9370 / 100 := by
    intro m hm1 hmH
    have hsmall : Real.pi * (900 : ℝ) / (524288 : ℝ) ≤ 1 / 4 := by have := Real.pi_lt_four; linarith
    refine (inv_two_sin_le (a := 900) (by norm_num) hm1 hmH hsmall).trans (by norm_num)
  have hterm_m : ∀ m, 900 ≤ m → m ≤ 262144 →
      ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m‖ +
      ‖shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m‖ +
      ‖shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m‖ ≤
      (5 * (10 : ℝ) ^ 11) * (P0max m) ^ 34 := by
    intro m hm1 hmH
    have h1 := norm_threeShell_le_seven_term (m := m) (by omega) hmH (hS900 m hm1 hmH)
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
    refine h1.trans ?_
    have hcap : P0max m ≤ 85 / 900 :=
      max_le (norm_P0_le_cap_of_ge_900 (by omega) hm1 hmH)
        (max_le (norm_P0_le_cap_of_ge_900 (by omega) hm1 hmH)
                (norm_P0_le_cap_of_ge_900 (by omega) hm1 hmH))
    have hP0_nn : 0 ≤ P0max m := le_trans (norm_nonneg _) (le_max_left _ _)
    have hsplit : ((List.range 7).map (fun d =>
        ((cCollapsedHi.getD d 0 : ℝ) / (10 : ℝ) ^ 10) *
          (9370 / 100 : ℝ) ^ (d + 1) * (P0max m) ^ (40 - d))).sum ≤
        ((List.range 7).map (fun d =>
        ((cCollapsedHi.getD d 0 : ℝ) / (10 : ℝ) ^ 10) *
          (9370 / 100 : ℝ) ^ (d + 1) * (85 / 900 : ℝ) ^ (6 - d))).sum * (P0max m) ^ 34 := by
      have hmul_sum : ∀ (L : List ℕ), (∀ d ∈ L, d ≤ 6) →
          (L.map (fun d => ((cCollapsedHi.getD d 0 : ℝ) / (10 : ℝ) ^ 10) *
            (9370 / 100 : ℝ) ^ (d + 1) * (P0max m) ^ (40 - d))).sum ≤
          (L.map (fun d => ((cCollapsedHi.getD d 0 : ℝ) / (10 : ℝ) ^ 10) *
            (9370 / 100 : ℝ) ^ (d + 1) * (85 / 900 : ℝ) ^ (6 - d))).sum * (P0max m) ^ 34 := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons d rest ih =>
            intro hL
            have hd : d ≤ 6 := hL d (by simp)
            simp only [List.map_cons, List.sum_cons, add_mul]
            refine add_le_add ?_ (ih (fun x hx => hL x (by simp [hx])))
            have hexp : 40 - d = (6 - d) + 34 := by omega
            rw [hexp, pow_add, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hP0_nn 34)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0_nn hcap (6 - d)) (by positivity)
      exact hmul_sum (List.range 7) (fun d hd => by have := List.mem_range.mp hd; omega)
    exact hsplit.trans (mul_le_mul_of_nonneg_right reg3_Ctail_le (pow_nonneg hP0_nn 34))
  have hP0max_le : ∀ m, (P0max m) ^ 34 ≤
      ‖shellGenPoly 68225 0 (z m)‖ ^ 34 + ‖shellGenPoly 49152 0 (z m)‖ ^ 34 + ‖shellGenPoly 46580 0 (z m)‖ ^ 34 := by
    intro m
    dsimp only [P0max]
    rcases le_total ‖shellGenPoly 49152 0 (z m)‖ ‖shellGenPoly 46580 0 (z m)‖ with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total ‖shellGenPoly 68225 0 (z m)‖ ‖shellGenPoly 46580 0 (z m)‖ with h2 | h2
      · rw [max_eq_right h2]; linarith [pow_nonneg (norm_nonneg (shellGenPoly 68225 0 (z m))) 34, pow_nonneg (norm_nonneg (shellGenPoly 49152 0 (z m))) 34]
      · rw [max_eq_left h2]; linarith [pow_nonneg (norm_nonneg (shellGenPoly 49152 0 (z m))) 34, pow_nonneg (norm_nonneg (shellGenPoly 46580 0 (z m))) 34]
    · rw [max_eq_left h1]
      rcases le_total ‖shellGenPoly 68225 0 (z m)‖ ‖shellGenPoly 49152 0 (z m)‖ with h2 | h2
      · rw [max_eq_right h2]; linarith [pow_nonneg (norm_nonneg (shellGenPoly 68225 0 (z m))) 34, pow_nonneg (norm_nonneg (shellGenPoly 46580 0 (z m))) 34]
      · rw [max_eq_left h2]; linarith [pow_nonneg (norm_nonneg (shellGenPoly 49152 0 (z m))) 34, pow_nonneg (norm_nonneg (shellGenPoly 46580 0 (z m))) 34]
  have habel_cap : ∀ C, 0 < C →
      2 * (∑ m ∈ Finset.Ico 900 262144, ‖shellGenPoly C 0 (z m)‖ ^ 34) +
        ‖shellGenPoly C 0 (z 262144)‖ ^ 34 ≤ 1 / (10 : ℝ) ^ 33 := by
    intro C hC
    have h := abel_high_freq_tail_bound' (H := 262144) (C := C) (m_hi := 900) (m_cut := 41722)
      hC (by omega) (by omega) (by omega) cut_pi_41722_ok.1 (Or.inl cut_pi_41722_ok.2)
      (σ := 1 / 4000) (A_const := 85) (w0_hi := 501 / 1000000)
      (by norm_num) (w0_le_501 C) A_const_85_ok
    have h2H : 2 * 262144 = 524288 := by norm_num
    rw [h2H] at h
    exact h.trans reg3_P0_34_le
  have habs_main : |∑ m ∈ Finset.Ico 900 262144, threeShellFreqRe m +
      (shellFreqTerm 524288 (1 / 4000) 0 89197 68225 262144 +
       shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 262144 +
       shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 262144).re| ≤
      (5 * (10 : ℝ) ^ 11) * (2 * (∑ m ∈ Finset.Ico 900 262144, (P0max m) ^ 34) + (P0max 262144) ^ 34) := by
    refine (abs_add_le _ _).trans ?_
    have h1 : |∑ m ∈ Finset.Ico 900 262144, threeShellFreqRe m| ≤
        ∑ m ∈ Finset.Ico 900 262144, 2 * ((5 * (10 : ℝ) ^ 11) * (P0max m) ^ 34) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
      rw [Finset.mem_Ico] at hm
      unfold threeShellFreqRe
      simp only [show m ≠ 0 by omega, ↓reduceIte]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hre : |(shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m +
          shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m +
          shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m).re| ≤
          ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m‖ +
          ‖shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m‖ +
          ‖shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m‖ := by
        calc _ ≤ ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m +
              shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m +
              shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m‖ := Complex.abs_re_le_norm _
          _ ≤ ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 m +
              shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 m‖ +
              ‖shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 m‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_right (norm_add_le _ _) _
      exact hre.trans (hterm_m m hm.1 hm.2.le)
    have h2 : |(shellFreqTerm 524288 (1 / 4000) 0 89197 68225 262144 +
        shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 262144 +
        shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 262144).re| ≤
        (5 * (10 : ℝ) ^ 11) * (P0max 262144) ^ 34 := by
      have hre : |(shellFreqTerm 524288 (1 / 4000) 0 89197 68225 262144 +
          shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 262144 +
          shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 262144).re| ≤
          ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 262144‖ +
          ‖shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 262144‖ +
          ‖shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 262144‖ := by
        calc _ ≤ ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 262144 +
              shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 262144 +
              shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 262144‖ := Complex.abs_re_le_norm _
          _ ≤ ‖shellFreqTerm 524288 (1 / 4000) 0 89197 68225 262144 +
              shellFreqTerm 524288 (1 / 4000) 89197 95599 49152 262144‖ +
              ‖shellFreqTerm 524288 (1 / 4000) 95599 98264 46580 262144‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_right (norm_add_le _ _) _
      exact hre.trans (hterm_m 262144 (by omega) (le_refl _))
    rw [← Finset.mul_sum] at h1
    have hmul : ∑ m ∈ Finset.Ico 900 262144, (5 * (10 : ℝ) ^ 11) * (P0max m) ^ 34 =
        (5 * (10 : ℝ) ^ 11) * ∑ m ∈ Finset.Ico 900 262144, (P0max m) ^ 34 :=
      (Finset.mul_sum _ _ _).symm
    rw [hmul] at h1
    linarith
  refine habs_main.trans ?_
  have hsum_P0 : 2 * (∑ m ∈ Finset.Ico 900 262144, (P0max m) ^ 34) + (P0max 262144) ^ 34 ≤
      3 * (1 / (10 : ℝ) ^ 33) := by
    have h1 := Finset.sum_le_sum (fun m (_ : m ∈ Finset.Ico 900 262144) => hP0max_le m)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have h2 := hP0max_le 262144
    have ha := habel_cap 68225 (by omega)
    have hb := habel_cap 49152 (by omega)
    have hc := habel_cap 46580 (by omega)
    linarith
  have hfin : (5 * (10 : ℝ) ^ 11) * (3 * (1 / (10 : ℝ) ^ 33)) ≤ (1 : ℝ) / (10 : ℝ) ^ 21 := by norm_num
  exact (mul_le_mul_of_nonneg_left hsum_P0 (by positivity)).trans hfin

end TrialIHCertMid

end PrimeGap186
