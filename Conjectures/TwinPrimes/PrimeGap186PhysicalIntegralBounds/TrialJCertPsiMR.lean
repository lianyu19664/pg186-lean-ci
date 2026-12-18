import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapScale2

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

def upperPairs11Psi : List (Fin 11 × Fin 11) :=
  (List.finRange 11).flatMap fun s₁ =>
    ((List.finRange 11).filter (fun s₂ => decide (s₁.1 ≤ s₂.1))).map (fun s₂ => (s₁, s₂))

def psiMonomExps : List (List ℕ) := [
  [], [2], [3], [4], [5], [6], [7], [8],
  [9], [10], [11], [12], [2, 2], [2, 3], [2, 4], [2, 5],
  [2, 6], [2, 7], [2, 8], [2, 9], [2, 10], [3, 3], [3, 4], [3, 5],
  [3, 6], [3, 7], [3, 8], [3, 9], [4, 4], [4, 5], [4, 6], [4, 7],
  [4, 8], [5, 5], [5, 6], [5, 7], [6, 6], [2, 2, 2], [2, 2, 3], [2, 2, 4],
  [2, 2, 5], [2, 2, 6], [2, 2, 7], [2, 2, 8], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 3, 6],
  [2, 3, 7], [2, 4, 4], [2, 4, 5], [2, 4, 6], [2, 5, 5], [3, 3, 3], [3, 3, 4], [3, 3, 5],
  [3, 3, 6], [3, 4, 4], [3, 4, 5], [4, 4, 4], [2, 2, 2, 2], [2, 2, 2, 3], [2, 2, 2, 4], [2, 2, 2, 5],
  [2, 2, 2, 6], [2, 2, 3, 3], [2, 2, 3, 4], [2, 2, 3, 5], [2, 2, 4, 4], [2, 3, 3, 3], [2, 3, 3, 4], [3, 3, 3, 3],
  [2, 2, 2, 2, 2], [2, 2, 2, 2, 3], [2, 2, 2, 2, 4], [2, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2]
]

def psiMonomEdges : List (ℕ × ℕ × ℕ) := [
  (0, 2, 1), (0, 3, 1), (0, 4, 1), (0, 5, 1), (0, 6, 1), (0, 7, 1), (0, 8, 1), (0, 9, 1),
  (0, 10, 1), (0, 11, 1), (0, 12, 1), (1, 2, 2), (1, 3, 2), (1, 4, 2), (1, 5, 2), (1, 6, 2),
  (1, 7, 2), (1, 8, 2), (1, 9, 2), (1, 10, 2), (2, 3, 2), (2, 4, 2), (2, 5, 2), (2, 6, 2),
  (2, 7, 2), (2, 8, 2), (2, 9, 2), (3, 4, 2), (3, 5, 2), (3, 6, 2), (3, 7, 2), (3, 8, 2),
  (4, 5, 2), (4, 6, 2), (4, 7, 2), (5, 6, 2), (12, 2, 3), (12, 3, 3), (12, 4, 3), (12, 5, 3),
  (12, 6, 3), (12, 7, 3), (12, 8, 3), (13, 3, 3), (13, 4, 3), (13, 5, 3), (13, 6, 3), (13, 7, 3),
  (14, 4, 3), (14, 5, 3), (14, 6, 3), (15, 5, 3), (21, 3, 3), (21, 4, 3), (21, 5, 3), (21, 6, 3),
  (22, 4, 3), (22, 5, 3), (28, 4, 3), (37, 2, 4), (37, 3, 4), (37, 4, 4), (37, 5, 4), (37, 6, 4),
  (38, 3, 4), (38, 4, 4), (38, 5, 4), (39, 4, 4), (44, 3, 4), (44, 4, 4), (53, 3, 4), (60, 2, 5),
  (60, 3, 5), (60, 4, 5), (61, 3, 5), (72, 2, 6)
]

def psiUpper66Table : List (List (ℕ × ℕ)) := [
  [(1, 0)],
  [(39, 1)],
  [(39, 2)],
  [(39, 3)],
  [(39, 4)],
  [(39, 5)],
  [(39, 3), (1482, 12)],
  [(39, 4), (1482, 13)],
  [(39, 5), (1482, 14)],
  [(39, 5), (1482, 21)],
  [(39, 5), (4446, 14), (54834, 37)],
  [(39, 3), (1482, 12)],
  [(39, 4), (1482, 13)],
  [(39, 5), (1482, 14)],
  [(39, 6), (1482, 15)],
  [(39, 7), (1482, 16)],
  [(39, 5), (4446, 14), (54834, 37)],
  [(39, 6), (1482, 22), (2964, 15), (54834, 38)],
  [(39, 7), (1482, 28), (2964, 16), (54834, 39)],
  [(39, 7), (2964, 23), (1482, 16), (54834, 44)],
  [(39, 7), (5928, 16), (4446, 28), (329004, 39), (1974024, 60)],
  [(39, 5), (1482, 21)],
  [(39, 6), (1482, 22)],
  [(39, 7), (1482, 23)],
  [(39, 8), (1482, 24)],
  [(39, 6), (2964, 15), (1482, 22), (54834, 38)],
  [(39, 7), (2964, 23), (1482, 16), (54834, 44)],
  [(39, 8), (1482, 29), (1482, 17), (1482, 24), (54834, 45)],
  [(39, 8), (4446, 24), (54834, 53)],
  [(39, 8), (4446, 17), (4446, 29), (164502, 40), (1482, 24), (164502, 45), (1974024, 61)],
  [(39, 7), (1482, 28)],
  [(39, 8), (1482, 29)],
  [(39, 9), (1482, 30)],
  [(39, 7), (2964, 16), (1482, 28), (54834, 39)],
  [(39, 8), (1482, 24), (1482, 17), (1482, 29), (54834, 45)],
  [(39, 9), (2964, 30), (1482, 18), (54834, 49)],
  [(39, 9), (2964, 25), (1482, 30), (54834, 54)],
  [(39, 9), (4446, 18), (5928, 30), (164502, 41), (164502, 49), (1974024, 62)],
  [(39, 9), (1482, 33)],
  [(39, 10), (1482, 34)],
  [(39, 8), (2964, 17), (1482, 29), (54834, 40)],
  [(39, 9), (1482, 25), (1482, 18), (1482, 33), (54834, 46)],
  [(39, 10), (1482, 31), (1482, 19), (1482, 34), (54834, 50)],
  [(39, 10), (2964, 26), (1482, 34), (54834, 55)],
  [(39, 10), (4446, 19), (4446, 31), (164502, 42), (1482, 34), (164502, 50), (1974024, 63)],
  [(39, 11), (1482, 36)],
  [(39, 9), (2964, 18), (1482, 30), (54834, 41)],
  [(39, 10), (1482, 26), (1482, 19), (1482, 34), (54834, 47)],
  [(39, 11), (1482, 32), (1482, 20), (1482, 36), (54834, 51)],
  [(39, 11), (2964, 27), (1482, 36), (54834, 56)],
  [(39, 11), (4446, 20), (4446, 32), (164502, 43), (1482, 36), (164502, 51), (1974024, 64)],
  [(39, 7), (5928, 16), (4446, 28), (329004, 39), (1974024, 60)],
  [(39, 8), (1482, 24), (4446, 17), (4446, 29), (164502, 45), (164502, 40), (1974024, 61)],
  [(39, 9), (5928, 30), (4446, 18), (164502, 49), (164502, 41), (1974024, 62)],
  [(39, 9), (2964, 25), (1482, 30), (54834, 54), (2964, 18), (2964, 33), (219336, 46), (54834, 41), (1974024, 65)],
  [(39, 9), (7410, 18), (14820, 30), (548340, 41), (822510, 49), (19740240, 62), (69090840, 72)],
  [(39, 9), (2964, 25), (2964, 18), (2964, 33), (219336, 46), (1482, 30), (54834, 54), (54834, 41), (1974024, 65)],
  [(39, 10), (2964, 31), (2964, 19), (2964, 34), (109668, 50), (1482, 26), (54834, 57), (109668, 47), (54834, 42), (1974024, 66)],
  [(39, 10), (4446, 26), (4446, 34), (164502, 55), (1482, 19), (164502, 47), (1974024, 69)],
  [(39, 10), (5928, 19), (8892, 31), (329004, 42), (5928, 34), (658008, 50), (7896096, 63), (1482, 26), (219336, 47), (164502, 57), (11844144, 66), (69090840, 73)],
  [(39, 11), (4446, 32), (2964, 20), (2964, 36), (219336, 51), (54834, 59), (54834, 43), (1974024, 68)],
  [(39, 11), (2964, 27), (1482, 36), (54834, 56), (1482, 32), (2964, 35), (109668, 58), (1482, 20), (109668, 48), (54834, 51), (1974024, 70)],
  [(39, 11), (5928, 20), (10374, 32), (329004, 43), (5928, 36), (877344, 51), (7896096, 64), (164502, 59), (11844144, 68), (69090840, 74)],
  [(39, 11), (5928, 27), (4446, 36), (329004, 56), (1974024, 71)],
  [(39, 11), (4446, 20), (4446, 32), (164502, 43), (1482, 36), (164502, 51), (1974024, 64), (2964, 27), (8892, 35), (329004, 48), (329004, 52), (329004, 58), (11844144, 67), (54834, 56), (5922072, 70), (69090840, 75)],
  [(39, 11), (8892, 20), (22230, 32), (822510, 43), (14820, 36), (3290040, 51), (39480480, 64), (822510, 59), (88831080, 68), (1036362600, 74), (2349088560, 76)]
]

private def eraseFirstPair (x : ℕ × List ℕ) : List (ℕ × List ℕ) → Option (List (ℕ × List ℕ))
  | [] => none
  | y :: ys =>
      if x == y then some ys
      else match eraseFirstPair x ys with
        | some rest => some (y :: rest)
        | none => none

private lemma eraseFirstPair_perm {x : ℕ × List ℕ} :
    ∀ {ys rest : List (ℕ × List ℕ)}, eraseFirstPair x ys = some rest → ys.Perm (x :: rest)
  | [], _, h => by simp [eraseFirstPair] at h
  | y :: ys, rest, h => by
      unfold eraseFirstPair at h
      split_ifs at h with hxy
      · simp only [Option.some.injEq] at h
        have heq : x = y := beq_iff_eq.mp hxy
        subst heq; subst h; exact List.Perm.refl _
      · cases hrec : eraseFirstPair x ys with
        | none => simp [hrec] at h
        | some r =>
            simp only [hrec, Option.some.injEq] at h
            subst h
            exact (List.Perm.cons y (eraseFirstPair_perm hrec)).trans (List.Perm.swap x y r)

private def listPermPair : List (ℕ × List ℕ) → List (ℕ × List ℕ) → Bool
  | [], [] => true
  | x :: xs, ys =>
      match eraseFirstPair x ys with
      | some rest => listPermPair xs rest
      | none => false
  | _, _ => false

private lemma listPermPair_perm :
    ∀ {xs ys : List (ℕ × List ℕ)}, listPermPair xs ys = true → xs.Perm ys
  | [], [], _ => List.Perm.nil
  | [], _ :: _, h => by simp [listPermPair] at h
  | x :: xs, ys, h => by
      unfold listPermPair at h
      cases he : eraseFirstPair x ys with
      | none => simp [he] at h
      | some rest =>
          simp only [he] at h
          exact (List.Perm.cons x (listPermPair_perm h)).trans (eraseFirstPair_perm he).symm

lemma psiMonomExps_len : psiMonomExps.length = 77 := by decide
lemma psiMonomEdges_len : psiMonomEdges.length = 76 := by decide
lemma psiMonomExps_zero : psiMonomExps.getD 0 [] = [] := by decide
lemma psiUpper66Table_len : psiUpper66Table.length = 66 := by decide
lemma upperPairs11Psi_len : upperPairs11Psi.length = 66 := by decide

private def checkMonomEdges : Bool :=
  (List.range 76).all fun k =>
    let ed := psiMonomEdges.getD k (0, 0, 0)
    decide (ed.1 < k + 1) && decide (ed.2.1 < 13) && decide (ed.2.2 ≤ 6) &&
      (psiMonomExps.getD (k + 1) [] == psiMonomExps.getD ed.1 [] ++ [ed.2.1]) &&
      decide ((psiMonomExps.getD (k + 1) []).length = ed.2.2)

private lemma checkMonomEdges_true : checkMonomEdges = true := by decide +kernel

lemma psiMonomEdges_valid (k : ℕ) (hk : k < 76) :
    let ed := psiMonomEdges.getD k (0, 0, 0)
    ed.1 < k + 1 ∧ ed.2.1 < 13 ∧ ed.2.2 ≤ 6 ∧
      psiMonomExps.getD (k + 1) [] = psiMonomExps.getD ed.1 [] ++ [ed.2.1] ∧
      (psiMonomExps.getD (k + 1) []).length = ed.2.2 := by
  have h := List.all_eq_true.mp checkMonomEdges_true k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private def checkUpper66 : Bool :=
  (List.range 66).all fun k =>
    let idx := upperPairs11Psi.getD k (⟨0, by decide⟩, ⟨0, by decide⟩)
    let row := psiUpper66Table.getD k []
    let expanded := row.map (fun p => (p.1, psiMonomExps.getD p.2 []))
    row.all (fun p =>
      decide (p.2 < 77) &&
      decide ((psiMonomExps.getD p.2 []).sum = trialAngularDeg idx.1 + trialAngularDeg idx.2) &&
      decide ((psiMonomExps.getD p.2 []).length ≤ 6)) &&
    listPermPair (pairTuples39 idx.1 idx.2) expanded &&
    listPermPair (pairTuples39 idx.2 idx.1) (pairTuples39 idx.1 idx.2)

private lemma checkUpper66_true : checkUpper66 = true := by decide +kernel

lemma psiUpper66_valid (k : ℕ) (hk : k < 66) :
    let idx := upperPairs11Psi.getD k (⟨0, by decide⟩, ⟨0, by decide⟩)
    let row := psiUpper66Table.getD k []
    (∀ p ∈ row, p.2 < 77 ∧
      (psiMonomExps.getD p.2 []).sum = trialAngularDeg idx.1 + trialAngularDeg idx.2 ∧
      (psiMonomExps.getD p.2 []).length ≤ 6) ∧
    (pairTuples39 idx.1 idx.2).Perm (row.map (fun p => (p.1, psiMonomExps.getD p.2 []))) ∧
    (pairTuples39 idx.2 idx.1).Perm (pairTuples39 idx.1 idx.2) := by
  have h := List.all_eq_true.mp checkUpper66_true k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true] at h
  refine ⟨fun p hp => ?_, listPermPair_perm h.1.2, listPermPair_perm h.2⟩
  have hp' := List.all_eq_true.mp h.1.1 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
  exact ⟨hp'.1.1, hp'.1.2, hp'.2⟩

end PrimeGap186PhysicalIntegralBounds
