import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCommon

open scoped BigOperators
open Real Complex

namespace PrimeGap186

section TrialJCertCommonBlocks

/-- Exact `IBox` Taylor coefficients for `1 / (A + B * u)` up to degree `D - 1`. -/
def invLinCoeffsBox (A B : IBox) (D : ℕ) : List IBox :=
  let invA := A.invPos
  let ratio := B.neg.mulFast invA
  (List.range D).map (fun k => (ratio.pow k).mulFast invA)

/-- Exact `IBox` Taylor coefficients for `1 / (A + B * u)^2` up to degree `D - 1`. -/
def invLinSqCoeffsBox (A B : IBox) (D : ℕ) : List IBox :=
  let invA := A.invPos
  let invA2 := invA.mulFast invA
  let ratio := B.neg.mulFast invA
  (List.range D).map (fun k => ((IBox.ofInt ((k + 1 : ℕ) : ℤ)).mulFast (ratio.pow k)).mulFast invA2)

lemma PolyMem_invLinCoeffsBox {A B : ℝ} {AB BB : IBox}
    (hA : AB.mem A) (hB : BB.mem B) (hApos : 0 < AB.lo) (D : ℕ) :
    PolyMem (invLinCoeffsBox AB BB D) (invLinCoeffs A B D) := by
  have hA_rpos : 0 < A := by
    have : (0 : ℝ) < (AB.lo : ℝ) / (iScale : ℝ) := div_pos (Int.cast_pos.mpr hApos) iScale_pos
    exact lt_of_lt_of_le this hA.1
  have hinv : AB.invPos.mem (1 / A) := by
    simpa only [one_div] using IBox.mem_invPos hA hApos
  have hrat : (BB.neg.mulFast AB.invPos).mem (-B / A) := by
    have h := IBox.mem_mulFast (IBox.mem_neg hB) hinv
    simpa only [div_eq_mul_inv, one_div, one_mul] using h
  have haux : ∀ L : List ℕ, PolyMem
      (L.map (fun k => ((BB.neg.mulFast AB.invPos).pow k).mulFast AB.invPos))
      (L.map (fun k => ((-B / A) ^ k) / A)) := by
    intro L
    induction L with
    | nil => trivial
    | cons k ks ih =>
        refine ⟨?_, ih⟩
        have h := IBox.mem_mulFast (IBox.mem_pow hrat k) hinv
        simpa only [div_eq_mul_inv, one_div, one_mul] using h
  exact haux (List.range D)

lemma PolyMem_invLinSqCoeffsBox {A B : ℝ} {AB BB : IBox}
    (hA : AB.mem A) (hB : BB.mem B) (hApos : 0 < AB.lo) (D : ℕ) :
    PolyMem (invLinSqCoeffsBox AB BB D) (invLinSqCoeffs A B D) := by
  have hinv : AB.invPos.mem (1 / A) := by
    simpa only [one_div] using IBox.mem_invPos hA hApos
  have hinv2 : (AB.invPos.mulFast AB.invPos).mem (1 / A ^ 2) := by
    have h := IBox.mem_mulFast hinv hinv
    have heq : 1 / A * (1 / A) = 1 / A ^ 2 := by ring
    rwa [heq] at h
  have hrat : (BB.neg.mulFast AB.invPos).mem (-B / A) := by
    have h := IBox.mem_mulFast (IBox.mem_neg hB) hinv
    simpa only [div_eq_mul_inv, one_div, one_mul] using h
  have haux : ∀ L : List ℕ, PolyMem
      (L.map (fun k => ((IBox.ofInt ((k + 1 : ℕ) : ℤ)).mulFast ((BB.neg.mulFast AB.invPos).pow k)).mulFast (AB.invPos.mulFast AB.invPos)))
      (L.map (fun k => ((k + 1 : ℕ) : ℝ) * ((-B / A) ^ k) / A ^ 2)) := by
    intro L
    induction L with
    | nil => trivial
    | cons k ks ih =>
        refine ⟨?_, ih⟩
        have hk : (IBox.ofInt ((k + 1 : ℕ) : ℤ)).mem ((k + 1 : ℕ) : ℝ) := by
          simpa only [Int.cast_natCast] using IBox.mem_ofInt ((k + 1 : ℕ) : ℤ)
        have h := IBox.mem_mulFast (IBox.mem_mulFast hk (IBox.mem_pow hrat k)) hinv2
        have heq : ((k + 1 : ℕ) : ℝ) * (-B / A) ^ k * (1 / A ^ 2) =
            ((k + 1 : ℕ) : ℝ) * (-B / A) ^ k / A ^ 2 := by ring
        rwa [heq] at h
  exact haux (List.range D)

/-- Certified `IBox` polynomial for `(trialMesh / cNorm) * profSqPoly jc W D`. -/
def normWeightLtCPolyBox (jc W D : ℕ) : List IBox :=
  let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100))
  let B1 := wh.mulFast (IBox.ofRat 1 100)
  let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5))
  let B2 := wh.mulFast (IBox.ofRat 907 5)
  let sc := IBox.ofRat (2742997 * 10000000000000000) (258046918656 * 212181325411832)
  polyScaleBox sc (polyAddBox
    (polyAddBox
      (polyScaleBox (IBox.ofRat 441 40000) (invLinSqCoeffsBox A1 B1 D))
      (polyScaleBox (IBox.ofRat 32041 40000) (invLinSqCoeffsBox A2 B2 D)))
    (polyAddBox
      (polyScaleBox (IBox.ofRat (-3759) 362780000) (invLinCoeffsBox A1 B1 D))
      (polyScaleBox (IBox.ofRat 3409413 18139000) (invLinCoeffsBox A2 B2 D))))

/-- Certified `IBox` error upper bound for `(trialMesh / cNorm) * profSqPolyErr jc W D`. -/
def normWeightLtCErrBox (jc W D : ℕ) : IBox :=
  let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100))
  let B1 := wh.mulFast (IBox.ofRat 1 100)
  let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5))
  let B2 := wh.mulFast (IBox.ofRat 907 5)
  let r1 := B1.mulFast A1.invPos
  let r2 := B2.mulFast A2.invPos
  let omr1 := (IBox.ofInt 1).sub r1
  let omr2 := (IBox.ofInt 1).sub r2
  let t1 := (((IBox.ofInt ((D + 1 : ℕ) : ℤ)).sub ((IBox.ofInt (D : ℤ)).mulFast r1)).mulFast (r1.pow D)).mulFast
    ((A1.mulFast A1).mulFast (omr1.mulFast omr1)).invPos
  let t2 := (((IBox.ofInt ((D + 1 : ℕ) : ℤ)).sub ((IBox.ofInt (D : ℤ)).mulFast r2)).mulFast (r2.pow D)).mulFast
    ((A2.mulFast A2).mulFast (omr2.mulFast omr2)).invPos
  let t3 := (r1.pow D).mulFast (A1.mulFast omr1).invPos
  let t4 := (r2.pow D).mulFast (A2.mulFast omr2).invPos
  let sc := IBox.ofRat (2742997 * 10000000000000000) (258046918656 * 212181325411832)
  sc.mulFast ((((IBox.ofRat 441 40000).mulFast t1).add ((IBox.ofRat 32041 40000).mulFast t2)).add
    (((IBox.ofRat 3759 362780000).mulFast t3).add ((IBox.ofRat 3409413 18139000).mulFast t4)))

lemma mem_normWeightLtCPolyBox (jc W D : ℕ)
    (hA1 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).lo)
    (hA2 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).lo) :
    PolyMem (normWeightLtCPolyBox jc W D)
      (polyScale ((trialMesh : ℝ) / (cNorm : ℝ)) (profSqPoly jc W D)) := by
  have htc : (IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mem (trialCellMidpoint jc : ℝ) := by
    have h1 := IBox.mem_ofRat ((2 * (jc : ℤ) + 1) * 2742997) (by decide +kernel : (0 : ℤ) < 2 * 258046918656)
    have heq : (((2 * (jc : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint jc : ℝ) := by
      unfold trialCellMidpoint trialMesh; push_cast; ring
    rwa [heq] at h1
  have hwh : (IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mem ((W : ℝ) * (trialMesh : ℝ)) := by
    have h1 := IBox.mem_ofRat ((W : ℤ) * 2742997) (by decide +kernel : (0 : ℤ) < 258046918656)
    have heq : (((W : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (W : ℝ) * (trialMesh : ℝ) := by
      unfold trialMesh; push_cast; ring
    rwa [heq] at h1
  have h100 : (IBox.ofRat 1 100).mem (1 / 100 : ℝ) := by
    simpa using IBox.mem_ofRat 1 (by decide +kernel : (0 : ℤ) < 100)
  have h907 : (IBox.ofRat 907 5).mem (907 / 5 : ℝ) := by
    simpa using IBox.mem_ofRat 907 (by decide +kernel : (0 : ℤ) < 5)
  have hA1m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).mem
      (1 + (trialCellMidpoint jc : ℝ) / 100) := by
    have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h100)
    have heq : (1 : ℝ) + (trialCellMidpoint jc : ℝ) * (1 / 100) = 1 + (trialCellMidpoint jc : ℝ) / 100 := by ring
    rwa [heq] at h
  have hB1m : ((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 1 100)).mem
      ((W : ℝ) * (trialMesh : ℝ) / 100) := by
    have h := IBox.mem_mulFast hwh h100
    have heq : (W : ℝ) * (trialMesh : ℝ) * (1 / 100) = (W : ℝ) * (trialMesh : ℝ) / 100 := by ring
    rwa [heq] at h
  have hA2m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mem
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
    have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h907)
    have heq : (1 : ℝ) + (trialCellMidpoint jc : ℝ) * (907 / 5) = 1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ) := by ring
    rwa [heq] at h
  have hB2m : ((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mem
      ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) := by
    have h := IBox.mem_mulFast hwh h907
    have heq : (W : ℝ) * (trialMesh : ℝ) * (907 / 5) = (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) := by ring
    rwa [heq] at h
  have hsc : (IBox.ofRat (2742997 * 10000000000000000) (258046918656 * 212181325411832)).mem
      ((trialMesh : ℝ) / (cNorm : ℝ)) := by
    have h1 := IBox.mem_ofRat (2742997 * 10000000000000000) (by decide +kernel : (0 : ℤ) < 258046918656 * 212181325411832)
    have heq : ((2742997 * 10000000000000000 : ℤ) : ℝ) / ((258046918656 * 212181325411832 : ℤ) : ℝ) =
        (trialMesh : ℝ) / (cNorm : ℝ) := by unfold trialMesh cNorm; norm_num
    rwa [heq] at h1
  unfold normWeightLtCPolyBox profSqPoly
  dsimp only
  refine PolyMem.scale hsc (PolyMem.add (PolyMem.add ?_ ?_) (PolyMem.add ?_ ?_))
  · exact PolyMem.scale (by simpa using IBox.mem_ofRat 441 (by decide +kernel : (0 : ℤ) < 40000)) (PolyMem_invLinSqCoeffsBox hA1m hB1m hA1 D)
  · exact PolyMem.scale (by simpa using IBox.mem_ofRat 32041 (by decide +kernel : (0 : ℤ) < 40000)) (PolyMem_invLinSqCoeffsBox hA2m hB2m hA2 D)
  · exact PolyMem.scale (by simpa only [Int.cast_neg, Int.cast_ofNat, neg_div] using IBox.mem_ofRat (-3759) (by decide +kernel : (0 : ℤ) < 362780000)) (PolyMem_invLinCoeffsBox hA1m hB1m hA1 D)
  · exact PolyMem.scale (by simpa using IBox.mem_ofRat 3409413 (by decide +kernel : (0 : ℤ) < 18139000)) (PolyMem_invLinCoeffsBox hA2m hB2m hA2 D)

/-- The 56 adaptive blocks `(a, b, jc, W)` partitioning `[0, 35265)`. -/
def commonJBlocks : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 108, 54, 54),
  (108, 238, 173, 65),
  (238, 396, 317, 79),
  (396, 588, 492, 96),
  (588, 820, 704, 116),
  (820, 1100, 960, 140),
  (1100, 1438, 1269, 169),
  (1438, 1848, 1643, 205),
  (1848, 2344, 2096, 248),
  (2344, 2944, 2644, 300),
  (2944, 3644, 3294, 350),
  (3644, 4344, 3994, 350),
  (4344, 5044, 4694, 350),
  (5044, 5744, 5394, 350),
  (5744, 6444, 6094, 350),
  (6444, 7144, 6794, 350),
  (7144, 7844, 7494, 350),
  (7844, 8544, 8194, 350),
  (8544, 9244, 8894, 350),
  (9244, 9944, 9594, 350),
  (9944, 10644, 10294, 350),
  (10644, 11344, 10994, 350),
  (11344, 12044, 11694, 350),
  (12044, 12744, 12394, 350),
  (12744, 13444, 13094, 350),
  (13444, 14144, 13794, 350),
  (14144, 14844, 14494, 350),
  (14844, 15544, 15194, 350),
  (15544, 16244, 15894, 350),
  (16244, 16944, 16594, 350),
  (16944, 17644, 17294, 350),
  (17644, 18344, 17994, 350),
  (18344, 19044, 18694, 350),
  (19044, 19744, 19394, 350),
  (19744, 20444, 20094, 350),
  (20444, 21144, 20794, 350),
  (21144, 21844, 21494, 350),
  (21844, 22544, 22194, 350),
  (22544, 23244, 22894, 350),
  (23244, 23944, 23594, 350),
  (23944, 24644, 24294, 350),
  (24644, 25344, 24994, 350),
  (25344, 26044, 25694, 350),
  (26044, 26744, 26394, 350),
  (26744, 27444, 27094, 350),
  (27444, 28144, 27794, 350),
  (28144, 28844, 28494, 350),
  (28844, 29544, 29194, 350),
  (29544, 30244, 29894, 350),
  (30244, 30944, 30594, 350),
  (30944, 31644, 31294, 350),
  (31644, 32344, 31994, 350),
  (32344, 33044, 32694, 350),
  (33044, 33744, 33394, 350),
  (33744, 34444, 34094, 350),
  (34444, 35144, 34794, 350),
  (35144, 35265, 35204, 60)
]

/-- Certified `errInt` (at scale `iScale`) for each of the 56 common blocks. -/
def commonJBlockErrs : List ℤ := [
  227383, 151562, 111028, 80292, 54710, 37029, 25261, 18097, 12605, 8799, 4451, 594, 107, 24,
  7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1
]

/-- Compute the `n`-th moment `IBox` of `normWeight C` on common block `idx` via `polyMomentBox`. -/
def commonBlockMomsCompute (idx Nt : ℕ) : List IBox :=
  let blk := commonJBlocks.getD idx (0, 0, 0, 1)
  let a := blk.1; let b := blk.2.1; let jc := blk.2.2.1; let W := blk.2.2.2
  let csB := normWeightLtCPolyBox jc W 10
  let errInt := commonJBlockErrs.getD idx 0
  let sps := shiftedPowSums a b jc (10 + Nt)
  (List.range Nt).map (fun n => polyMomentBox a b jc W n csB sps errInt)

lemma commonJBlocks_chain :
    blocksChained (commonJBlocks.map (fun t => (t.1, t.2.1))) = true := by decide +kernel

lemma commonJBlocks_bounds :
    commonJBlocks.all (fun t => decide (t.1 ≤ t.2.1 ∧ t.2.1 ≤ 35265 ∧ 0 < t.2.2.2 ∧
      t.2.2.1 - t.1 ≤ t.2.2.2 ∧ t.2.1 - 1 - t.2.2.1 ≤ t.2.2.2)) = true := by decide +kernel

/-- On `j < C`, `normWeight C j` equals `(trialMesh / cNorm) * (trialProfileValue j)^2`. -/
lemma normWeight_eq_of_lt {C j : ℕ} (hC : 0 < C) (hj : j < C) :
    normWeight C j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 := by
  unfold normWeight
  rw [rhoBar_eq_one_of_lt hC hj]
  ring

/-- On `j < C`, `normWeightLo C j` equals `(trialMesh / cNorm) * (trialProfileValue j)^2`. -/
lemma normWeightLo_eq_of_lt {C j : ℕ} (hC : 0 < C) (hj : j < C) :
    normWeightLo C j = ((trialMesh : ℝ) / (cNorm : ℝ)) * (trialProfileValue j : ℝ) ^ 2 := by
  unfold normWeightLo rhoBarLo
  have hlt : j < 2 * C := by omega
  rw [if_pos hlt, rhoBar_eq_one_of_lt hC hj]
  ring

/-- Soundness of `normWeightLtCErrBox`: encloses `(trialMesh / cNorm) * profSqPolyErr jc W D`. -/
lemma mem_normWeightLtCErrBox (jc W D : ℕ)
    (hA1 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).lo)
    (hA2 : 0 < ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).lo)
    (hD1 : 0 < (let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656);
      let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656;
      let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100));
      let B1 := wh.mulFast (IBox.ofRat 1 100);
      let omr1 := (IBox.ofInt 1).sub (B1.mulFast A1.invPos);
      ((A1.mulFast A1).mulFast (omr1.mulFast omr1))).lo)
    (hD2 : 0 < (let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656);
      let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656;
      let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5));
      let B2 := wh.mulFast (IBox.ofRat 907 5);
      let omr2 := (IBox.ofInt 1).sub (B2.mulFast A2.invPos);
      ((A2.mulFast A2).mulFast (omr2.mulFast omr2))).lo)
    (hD3 : 0 < (let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656);
      let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656;
      let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100));
      let B1 := wh.mulFast (IBox.ofRat 1 100);
      let omr1 := (IBox.ofInt 1).sub (B1.mulFast A1.invPos);
      (A1.mulFast omr1)).lo)
    (hD4 : 0 < (let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656);
      let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656;
      let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5));
      let B2 := wh.mulFast (IBox.ofRat 907 5);
      let omr2 := (IBox.ofInt 1).sub (B2.mulFast A2.invPos);
      (A2.mulFast omr2)).lo) :
    (normWeightLtCErrBox jc W D).mem
      (((trialMesh : ℝ) / (cNorm : ℝ)) * profSqPolyErr jc W D) := by
  have htc : (IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mem (trialCellMidpoint jc : ℝ) := by
    have h1 := IBox.mem_ofRat ((2 * (jc : ℤ) + 1) * 2742997) (by decide +kernel : (0 : ℤ) < 2 * 258046918656)
    have heq : (((2 * (jc : ℤ) + 1) * 2742997 : ℤ) : ℝ) / ((2 * 258046918656 : ℤ) : ℝ) = (trialCellMidpoint jc : ℝ) := by
      unfold trialCellMidpoint trialMesh; push_cast; ring
    rwa [heq] at h1
  have hwh : (IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mem ((W : ℝ) * (trialMesh : ℝ)) := by
    have h1 := IBox.mem_ofRat ((W : ℤ) * 2742997) (by decide +kernel : (0 : ℤ) < 258046918656)
    have heq : (((W : ℤ) * 2742997 : ℤ) : ℝ) / ((258046918656 : ℤ) : ℝ) = (W : ℝ) * (trialMesh : ℝ) := by
      unfold trialMesh; push_cast; ring
    rwa [heq] at h1
  have h100 : (IBox.ofRat 1 100).mem (1 / 100 : ℝ) := by
    simpa using IBox.mem_ofRat 1 (by decide +kernel : (0 : ℤ) < 100)
  have h907 : (IBox.ofRat 907 5).mem (907 / 5 : ℝ) := by
    simpa using IBox.mem_ofRat 907 (by decide +kernel : (0 : ℤ) < 5)
  have hA1m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).mem
      (1 + (trialCellMidpoint jc : ℝ) / 100) := by
    have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h100)
    have heq : (1 : ℝ) + (trialCellMidpoint jc : ℝ) * (1 / 100) = 1 + (trialCellMidpoint jc : ℝ) / 100 := by ring
    rwa [heq] at h
  have hB1m : ((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 1 100)).mem
      ((W : ℝ) * (trialMesh : ℝ) / 100) := by
    have h := IBox.mem_mulFast hwh h100
    have heq : (W : ℝ) * (trialMesh : ℝ) * (1 / 100) = (W : ℝ) * (trialMesh : ℝ) / 100 := by ring
    rwa [heq] at h
  have hA2m : ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).mem
      (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ)) := by
    have h := IBox.mem_add (by simpa using IBox.mem_ofInt 1) (IBox.mem_mulFast htc h907)
    have heq : (1 : ℝ) + (trialCellMidpoint jc : ℝ) * (907 / 5) = 1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ) := by ring
    rwa [heq] at h
  have hB2m : ((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mem
      ((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) := by
    have h := IBox.mem_mulFast hwh h907
    have heq : (W : ℝ) * (trialMesh : ℝ) * (907 / 5) = (907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ)) := by ring
    rwa [heq] at h
  have hr1 : (((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 1 100)).mulFast
      ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 1 100))).invPos).mem
      (((W : ℝ) * (trialMesh : ℝ) / 100) / (1 + (trialCellMidpoint jc : ℝ) / 100)) := by
    have h := IBox.mem_mulFast hB1m (IBox.mem_invPos hA1m hA1)
    simpa only [div_eq_mul_inv] using h
  have hr2 : (((IBox.ofRat ((W : ℤ) * 2742997) 258046918656).mulFast (IBox.ofRat 907 5)).mulFast
      ((IBox.ofInt 1).add ((IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)).mulFast (IBox.ofRat 907 5))).invPos).mem
      (((907 / 5 : ℝ) * ((W : ℝ) * (trialMesh : ℝ))) / (1 + (907 / 5 : ℝ) * (trialCellMidpoint jc : ℝ))) := by
    have h := IBox.mem_mulFast hB2m (IBox.mem_invPos hA2m hA2)
    simpa only [div_eq_mul_inv] using h
  have homr1 := IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr1
  have homr2 := IBox.mem_sub (by simpa using IBox.mem_ofInt 1) hr2
  have hsc : (IBox.ofRat (2742997 * 10000000000000000) (258046918656 * 212181325411832)).mem
      ((trialMesh : ℝ) / (cNorm : ℝ)) := by
    have h1 := IBox.mem_ofRat (2742997 * 10000000000000000) (by decide +kernel : (0 : ℤ) < 258046918656 * 212181325411832)
    have heq : ((2742997 * 10000000000000000 : ℤ) : ℝ) / ((258046918656 * 212181325411832 : ℤ) : ℝ) =
        (trialMesh : ℝ) / (cNorm : ℝ) := by unfold trialMesh cNorm; norm_num
    rwa [heq] at h1
  have hD1m := IBox.mem_invPos (IBox.mem_mulFast (IBox.mem_mulFast hA1m hA1m) (IBox.mem_mulFast homr1 homr1)) hD1
  have hD2m := IBox.mem_invPos (IBox.mem_mulFast (IBox.mem_mulFast hA2m hA2m) (IBox.mem_mulFast homr2 homr2)) hD2
  have hD3m := IBox.mem_invPos (IBox.mem_mulFast hA1m homr1) hD3
  have hD4m := IBox.mem_invPos (IBox.mem_mulFast hA2m homr2) hD4
  have hDp1 : (IBox.ofInt ((D + 1 : ℕ) : ℤ)).mem ((D + 1 : ℕ) : ℝ) := by
    simpa only [Int.cast_natCast] using IBox.mem_ofInt ((D + 1 : ℕ) : ℤ)
  have hD0 : (IBox.ofInt (D : ℤ)).mem (D : ℝ) := by
    simpa only [Int.cast_natCast] using IBox.mem_ofInt (D : ℤ)
  have ht1 := IBox.mem_mulFast (IBox.mem_mulFast (IBox.mem_sub hDp1 (IBox.mem_mulFast hD0 hr1)) (IBox.mem_pow hr1 D)) hD1m
  have ht2 := IBox.mem_mulFast (IBox.mem_mulFast (IBox.mem_sub hDp1 (IBox.mem_mulFast hD0 hr2)) (IBox.mem_pow hr2 D)) hD2m
  have ht3 := IBox.mem_mulFast (IBox.mem_pow hr1 D) hD3m
  have ht4 := IBox.mem_mulFast (IBox.mem_pow hr2 D) hD4m
  have hcomb := IBox.mem_mulFast hsc (IBox.mem_add
    (IBox.mem_add
      (IBox.mem_mulFast (by simpa using IBox.mem_ofRat 441 (by decide +kernel : (0 : ℤ) < 40000)) ht1)
      (IBox.mem_mulFast (by simpa using IBox.mem_ofRat 32041 (by decide +kernel : (0 : ℤ) < 40000)) ht2))
    (IBox.mem_add
      (IBox.mem_mulFast (by simpa using IBox.mem_ofRat 3759 (by decide +kernel : (0 : ℤ) < 362780000)) ht3)
      (IBox.mem_mulFast (by simpa using IBox.mem_ofRat 3409413 (by decide +kernel : (0 : ℤ) < 18139000)) ht4)))
  unfold normWeightLtCErrBox profSqPolyErr
  dsimp only at hcomb ⊢
  convert hcomb using 1
  simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, sq]
  ring

/-- Verified checker that every common block satisfies positivity and error bounds. -/
def checkCommonJBlock (blk : ℕ × ℕ × ℕ × ℕ) (errInt : ℤ) : Bool :=
  let jc := blk.2.2.1; let W := blk.2.2.2
  let tc := IBox.ofRat ((2 * (jc : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox.ofRat ((W : ℤ) * 2742997) 258046918656
  let A1 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 1 100))
  let B1 := wh.mulFast (IBox.ofRat 1 100)
  let A2 := (IBox.ofInt 1).add (tc.mulFast (IBox.ofRat 907 5))
  let B2 := wh.mulFast (IBox.ofRat 907 5)
  let omr1 := (IBox.ofInt 1).sub (B1.mulFast A1.invPos)
  let omr2 := (IBox.ofInt 1).sub (B2.mulFast A2.invPos)
  decide (0 < A1.lo) && decide (0 < A2.lo) &&
  decide (0 < omr1.lo) && decide (0 < omr2.lo) &&
  decide (0 < ((A1.mulFast A1).mulFast (omr1.mulFast omr1)).lo) &&
  decide (0 < ((A2.mulFast A2).mulFast (omr2.mulFast omr2)).lo) &&
  decide (0 < (A1.mulFast omr1).lo) && decide (0 < (A2.mulFast omr2).lo) &&
  decide (0 ≤ errInt) && decide ((normWeightLtCErrBox jc W 10).hi ≤ errInt)

lemma commonJBlocks_err_ok :
    (List.zipWith checkCommonJBlock commonJBlocks commonJBlockErrs).all id = true := by decide +kernel

lemma commonJBlocks_len_eq : commonJBlocks.length = 57 ∧ commonJBlockErrs.length = 57 := by decide +kernel

end TrialJCertCommonBlocks

end PrimeGap186
