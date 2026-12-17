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

/-- Precomputed literal 11x11 table of `pairTuples39 s₁ s₂` so the Lean kernel never
re-runs `expandSignatureNat 39` + `mergeNatTuples` inside per-frequency `decide +kernel`. -/
def pairTuples39Lit : List (List (List (ℕ × List ℕ))) := [
  [[(1, [])],
   [(39, [2])],
   [(39, [3])],
   [(39, [4])],
   [(39, [5])],
   [(39, [6])],
   [(39, [4]), (1482, [2, 2])],
   [(39, [5]), (1482, [2, 3])],
   [(39, [6]), (1482, [2, 4])],
   [(39, [6]), (1482, [3, 3])],
   [(39, [6]), (4446, [2, 4]), (54834, [2, 2, 2])]],
  [[(39, [2])],
   [(39, [4]), (1482, [2, 2])],
   [(39, [5]), (1482, [2, 3])],
   [(39, [6]), (1482, [2, 4])],
   [(39, [7]), (1482, [2, 5])],
   [(39, [8]), (1482, [2, 6])],
   [(39, [6]), (4446, [2, 4]), (54834, [2, 2, 2])],
   [(39, [7]), (1482, [3, 4]), (2964, [2, 5]), (54834, [2, 2, 3])],
   [(39, [8]), (1482, [4, 4]), (2964, [2, 6]), (54834, [2, 2, 4])],
   [(39, [8]), (2964, [3, 5]), (1482, [2, 6]), (54834, [2, 3, 3])],
   [(39, [8]), (5928, [2, 6]), (4446, [4, 4]), (329004, [2, 2, 4]), (1974024, [2, 2, 2, 2])]],
  [[(39, [3])],
   [(39, [5]), (1482, [2, 3])],
   [(39, [6]), (1482, [3, 3])],
   [(39, [7]), (1482, [3, 4])],
   [(39, [8]), (1482, [3, 5])],
   [(39, [9]), (1482, [3, 6])],
   [(39, [7]), (2964, [2, 5]), (1482, [3, 4]), (54834, [2, 2, 3])],
   [(39, [8]), (2964, [3, 5]), (1482, [2, 6]), (54834, [2, 3, 3])],
   [(39, [9]), (1482, [4, 5]), (1482, [2, 7]), (1482, [3, 6]), (54834, [2, 3, 4])],
   [(39, [9]), (4446, [3, 6]), (54834, [3, 3, 3])],
   [(39, [9]), (4446, [2, 7]), (4446, [4, 5]), (164502, [2, 2, 5]), (1482, [3, 6]), (164502, [2, 3, 4]), (1974024, [2, 2, 2, 3])]],
  [[(39, [4])],
   [(39, [6]), (1482, [2, 4])],
   [(39, [7]), (1482, [3, 4])],
   [(39, [8]), (1482, [4, 4])],
   [(39, [9]), (1482, [4, 5])],
   [(39, [10]), (1482, [4, 6])],
   [(39, [8]), (2964, [2, 6]), (1482, [4, 4]), (54834, [2, 2, 4])],
   [(39, [9]), (1482, [3, 6]), (1482, [2, 7]), (1482, [4, 5]), (54834, [2, 3, 4])],
   [(39, [10]), (2964, [4, 6]), (1482, [2, 8]), (54834, [2, 4, 4])],
   [(39, [10]), (2964, [3, 7]), (1482, [4, 6]), (54834, [3, 3, 4])],
   [(39, [10]), (4446, [2, 8]), (5928, [4, 6]), (164502, [2, 2, 6]), (164502, [2, 4, 4]), (1974024, [2, 2, 2, 4])]],
  [[(39, [5])],
   [(39, [7]), (1482, [2, 5])],
   [(39, [8]), (1482, [3, 5])],
   [(39, [9]), (1482, [4, 5])],
   [(39, [10]), (1482, [5, 5])],
   [(39, [11]), (1482, [5, 6])],
   [(39, [9]), (2964, [2, 7]), (1482, [4, 5]), (54834, [2, 2, 5])],
   [(39, [10]), (1482, [3, 7]), (1482, [2, 8]), (1482, [5, 5]), (54834, [2, 3, 5])],
   [(39, [11]), (1482, [4, 7]), (1482, [2, 9]), (1482, [5, 6]), (54834, [2, 4, 5])],
   [(39, [11]), (2964, [3, 8]), (1482, [5, 6]), (54834, [3, 3, 5])],
   [(39, [11]), (4446, [2, 9]), (4446, [4, 7]), (164502, [2, 2, 7]), (1482, [5, 6]), (164502, [2, 4, 5]), (1974024, [2, 2, 2, 5])]],
  [[(39, [6])],
   [(39, [8]), (1482, [2, 6])],
   [(39, [9]), (1482, [3, 6])],
   [(39, [10]), (1482, [4, 6])],
   [(39, [11]), (1482, [5, 6])],
   [(39, [12]), (1482, [6, 6])],
   [(39, [10]), (2964, [2, 8]), (1482, [4, 6]), (54834, [2, 2, 6])],
   [(39, [11]), (1482, [3, 8]), (1482, [2, 9]), (1482, [5, 6]), (54834, [2, 3, 6])],
   [(39, [12]), (1482, [4, 8]), (1482, [2, 10]), (1482, [6, 6]), (54834, [2, 4, 6])],
   [(39, [12]), (2964, [3, 9]), (1482, [6, 6]), (54834, [3, 3, 6])],
   [(39, [12]), (4446, [2, 10]), (4446, [4, 8]), (164502, [2, 2, 8]), (1482, [6, 6]), (164502, [2, 4, 6]), (1974024, [2, 2, 2, 6])]],
  [[(39, [4]), (1482, [2, 2])],
   [(39, [6]), (4446, [2, 4]), (54834, [2, 2, 2])],
   [(39, [7]), (1482, [3, 4]), (2964, [2, 5]), (54834, [2, 2, 3])],
   [(39, [8]), (1482, [4, 4]), (2964, [2, 6]), (54834, [2, 2, 4])],
   [(39, [9]), (1482, [4, 5]), (2964, [2, 7]), (54834, [2, 2, 5])],
   [(39, [10]), (1482, [4, 6]), (2964, [2, 8]), (54834, [2, 2, 6])],
   [(39, [8]), (5928, [2, 6]), (4446, [4, 4]), (329004, [2, 2, 4]), (1974024, [2, 2, 2, 2])],
   [(39, [9]), (1482, [3, 6]), (4446, [2, 7]), (4446, [4, 5]), (164502, [2, 3, 4]), (164502, [2, 2, 5]), (1974024, [2, 2, 2, 3])],
   [(39, [10]), (5928, [4, 6]), (4446, [2, 8]), (164502, [2, 4, 4]), (164502, [2, 2, 6]), (1974024, [2, 2, 2, 4])],
   [(39, [10]), (2964, [3, 7]), (1482, [4, 6]), (54834, [3, 3, 4]), (2964, [2, 8]), (2964, [5, 5]), (219336, [2, 3, 5]), (54834, [2, 2, 6]), (1974024, [2, 2, 3, 3])],
   [(39, [10]), (7410, [2, 8]), (14820, [4, 6]), (548340, [2, 2, 6]), (822510, [2, 4, 4]), (19740240, [2, 2, 2, 4]), (69090840, [2, 2, 2, 2, 2])]],
  [[(39, [5]), (1482, [2, 3])],
   [(39, [7]), (2964, [2, 5]), (1482, [3, 4]), (54834, [2, 2, 3])],
   [(39, [8]), (2964, [3, 5]), (1482, [2, 6]), (54834, [2, 3, 3])],
   [(39, [9]), (1482, [4, 5]), (1482, [3, 6]), (1482, [2, 7]), (54834, [2, 3, 4])],
   [(39, [10]), (1482, [5, 5]), (1482, [3, 7]), (1482, [2, 8]), (54834, [2, 3, 5])],
   [(39, [11]), (1482, [5, 6]), (1482, [3, 8]), (1482, [2, 9]), (54834, [2, 3, 6])],
   [(39, [9]), (4446, [2, 7]), (4446, [4, 5]), (164502, [2, 2, 5]), (1482, [3, 6]), (164502, [2, 3, 4]), (1974024, [2, 2, 2, 3])],
   [(39, [10]), (2964, [3, 7]), (2964, [2, 8]), (2964, [5, 5]), (219336, [2, 3, 5]), (1482, [4, 6]), (54834, [3, 3, 4]), (54834, [2, 2, 6]), (1974024, [2, 2, 3, 3])],
   [(39, [11]), (2964, [4, 7]), (2964, [2, 9]), (2964, [5, 6]), (109668, [2, 4, 5]), (1482, [3, 8]), (54834, [3, 4, 4]), (109668, [2, 3, 6]), (54834, [2, 2, 7]), (1974024, [2, 2, 3, 4])],
   [(39, [11]), (4446, [3, 8]), (4446, [5, 6]), (164502, [3, 3, 5]), (1482, [2, 9]), (164502, [2, 3, 6]), (1974024, [2, 3, 3, 3])],
   [(39, [11]), (5928, [2, 9]), (8892, [4, 7]), (329004, [2, 2, 7]), (5928, [5, 6]), (658008, [2, 4, 5]), (7896096, [2, 2, 2, 5]), (1482, [3, 8]), (219336, [2, 3, 6]), (164502, [3, 4, 4]), (11844144, [2, 2, 3, 4]), (69090840, [2, 2, 2, 2, 3])]],
  [[(39, [6]), (1482, [2, 4])],
   [(39, [8]), (2964, [2, 6]), (1482, [4, 4]), (54834, [2, 2, 4])],
   [(39, [9]), (1482, [3, 6]), (1482, [4, 5]), (1482, [2, 7]), (54834, [2, 3, 4])],
   [(39, [10]), (2964, [4, 6]), (1482, [2, 8]), (54834, [2, 4, 4])],
   [(39, [11]), (1482, [5, 6]), (1482, [4, 7]), (1482, [2, 9]), (54834, [2, 4, 5])],
   [(39, [12]), (1482, [6, 6]), (1482, [4, 8]), (1482, [2, 10]), (54834, [2, 4, 6])],
   [(39, [10]), (4446, [2, 8]), (5928, [4, 6]), (164502, [2, 2, 6]), (164502, [2, 4, 4]), (1974024, [2, 2, 2, 4])],
   [(39, [11]), (1482, [3, 8]), (2964, [2, 9]), (2964, [5, 6]), (109668, [2, 3, 6]), (2964, [4, 7]), (54834, [3, 4, 4]), (109668, [2, 4, 5]), (54834, [2, 2, 7]), (1974024, [2, 2, 3, 4])],
   [(39, [12]), (4446, [4, 8]), (2964, [2, 10]), (2964, [6, 6]), (219336, [2, 4, 6]), (54834, [4, 4, 4]), (54834, [2, 2, 8]), (1974024, [2, 2, 4, 4])],
   [(39, [12]), (2964, [3, 9]), (1482, [6, 6]), (54834, [3, 3, 6]), (1482, [4, 8]), (2964, [5, 7]), (109668, [3, 4, 5]), (1482, [2, 10]), (109668, [2, 3, 7]), (54834, [2, 4, 6]), (1974024, [2, 3, 3, 4])],
   [(39, [12]), (5928, [2, 10]), (10374, [4, 8]), (329004, [2, 2, 8]), (5928, [6, 6]), (877344, [2, 4, 6]), (7896096, [2, 2, 2, 6]), (164502, [4, 4, 4]), (11844144, [2, 2, 4, 4]), (69090840, [2, 2, 2, 2, 4])]],
  [[(39, [6]), (1482, [3, 3])],
   [(39, [8]), (1482, [2, 6]), (2964, [3, 5]), (54834, [2, 3, 3])],
   [(39, [9]), (4446, [3, 6]), (54834, [3, 3, 3])],
   [(39, [10]), (1482, [4, 6]), (2964, [3, 7]), (54834, [3, 3, 4])],
   [(39, [11]), (1482, [5, 6]), (2964, [3, 8]), (54834, [3, 3, 5])],
   [(39, [12]), (1482, [6, 6]), (2964, [3, 9]), (54834, [3, 3, 6])],
   [(39, [10]), (2964, [2, 8]), (1482, [4, 6]), (54834, [2, 2, 6]), (2964, [3, 7]), (2964, [5, 5]), (219336, [2, 3, 5]), (54834, [3, 3, 4]), (1974024, [2, 2, 3, 3])],
   [(39, [11]), (4446, [3, 8]), (1482, [2, 9]), (4446, [5, 6]), (164502, [2, 3, 6]), (164502, [3, 3, 5]), (1974024, [2, 3, 3, 3])],
   [(39, [12]), (1482, [4, 8]), (1482, [2, 10]), (1482, [6, 6]), (54834, [2, 4, 6]), (2964, [3, 9]), (2964, [5, 7]), (109668, [3, 4, 5]), (109668, [2, 3, 7]), (54834, [3, 3, 6]), (1974024, [2, 3, 3, 4])],
   [(39, [12]), (5928, [3, 9]), (4446, [6, 6]), (329004, [3, 3, 6]), (1974024, [3, 3, 3, 3])],
   [(39, [12]), (4446, [2, 10]), (4446, [4, 8]), (164502, [2, 2, 8]), (1482, [6, 6]), (164502, [2, 4, 6]), (1974024, [2, 2, 2, 6]), (2964, [3, 9]), (8892, [5, 7]), (329004, [2, 3, 7]), (329004, [2, 5, 5]), (329004, [3, 4, 5]), (11844144, [2, 2, 3, 5]), (54834, [3, 3, 6]), (5922072, [2, 3, 3, 4]), (69090840, [2, 2, 2, 3, 3])]],
  [[(39, [6]), (4446, [2, 4]), (54834, [2, 2, 2])],
   [(39, [8]), (5928, [2, 6]), (4446, [4, 4]), (329004, [2, 2, 4]), (1974024, [2, 2, 2, 2])],
   [(39, [9]), (1482, [3, 6]), (4446, [2, 7]), (4446, [4, 5]), (164502, [2, 3, 4]), (164502, [2, 2, 5]), (1974024, [2, 2, 2, 3])],
   [(39, [10]), (5928, [4, 6]), (4446, [2, 8]), (164502, [2, 4, 4]), (164502, [2, 2, 6]), (1974024, [2, 2, 2, 4])],
   [(39, [11]), (1482, [5, 6]), (4446, [2, 9]), (4446, [4, 7]), (164502, [2, 4, 5]), (164502, [2, 2, 7]), (1974024, [2, 2, 2, 5])],
   [(39, [12]), (1482, [6, 6]), (4446, [2, 10]), (4446, [4, 8]), (164502, [2, 4, 6]), (164502, [2, 2, 8]), (1974024, [2, 2, 2, 6])],
   [(39, [10]), (7410, [2, 8]), (14820, [4, 6]), (548340, [2, 2, 6]), (822510, [2, 4, 4]), (19740240, [2, 2, 2, 4]), (69090840, [2, 2, 2, 2, 2])],
   [(39, [11]), (1482, [3, 8]), (5928, [2, 9]), (5928, [5, 6]), (219336, [2, 3, 6]), (8892, [4, 7]), (164502, [3, 4, 4]), (329004, [2, 2, 7]), (658008, [2, 4, 5]), (11844144, [2, 2, 3, 4]), (7896096, [2, 2, 2, 5]), (69090840, [2, 2, 2, 2, 3])],
   [(39, [12]), (10374, [4, 8]), (5928, [2, 10]), (5928, [6, 6]), (877344, [2, 4, 6]), (164502, [4, 4, 4]), (329004, [2, 2, 8]), (11844144, [2, 2, 4, 4]), (7896096, [2, 2, 2, 6]), (69090840, [2, 2, 2, 2, 4])],
   [(39, [12]), (2964, [3, 9]), (1482, [6, 6]), (54834, [3, 3, 6]), (4446, [2, 10]), (8892, [5, 7]), (329004, [2, 3, 7]), (4446, [4, 8]), (329004, [3, 4, 5]), (164502, [2, 4, 6]), (5922072, [2, 3, 3, 4]), (164502, [2, 2, 8]), (329004, [2, 5, 5]), (11844144, [2, 2, 3, 5]), (1974024, [2, 2, 2, 6]), (69090840, [2, 2, 2, 3, 3])],
   [(39, [12]), (8892, [2, 10]), (22230, [4, 8]), (822510, [2, 2, 8]), (14820, [6, 6]), (3290040, [2, 4, 6]), (39480480, [2, 2, 2, 6]), (822510, [4, 4, 4]), (88831080, [2, 2, 4, 4]), (1036362600, [2, 2, 2, 2, 4]), (2349088560, [2, 2, 2, 2, 2, 2])]]
]

private lemma pairTuples39Lit_eq :
    pairTuples39Lit = (List.finRange 11).map (fun s₁ => (List.finRange 11).map (fun s₂ => pairTuples39 s₁ s₂)) := by
  decide +kernel

private lemma pairTuples39Lit_getD (s₁ s₂ : Fin 11) :
    (pairTuples39Lit.getD s₁.1 []).getD s₂.1 [] = pairTuples39 s₁ s₂ := by
  rw [pairTuples39Lit_eq, finRange11_map_getD, finRange11_map_getD]

/-- Structural-recursion upper bound `g` with `n ≤ g * g` (no WellFounded.fix). -/
private def natSqrtInit : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | fuel + 1, n, g => if Nat.ble n (g * g) then g else natSqrtInit fuel n (g * 4)

/-- Structural-recursion Newton step for integer sqrt (no WellFounded.fix). -/
private def natSqrtNewton : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | fuel + 1, n, g =>
      if Nat.beq g 0 then 0
      else
        let next := (g + n / g) / 2
        if Nat.ble (next + 1) g then natSqrtNewton fuel n next else g

/-- Kernel-fast `Nat.sqrt`: uses structural recursion and primitive `Nat.ble`/`Nat.beq`. -/
def natSqrtFast (n : ℕ) : ℕ :=
  if Nat.beq n 0 then 0
  else
    let g0 := natSqrtInit 64 n 1
    let s := natSqrtNewton 80 n g0
    if Nat.ble (s * s) n && Nat.ble (n + 1) ((s + 1) * (s + 1)) then s else Nat.sqrt n

lemma natSqrtFast_eq (n : ℕ) : natSqrtFast n = Nat.sqrt n := by
  unfold natSqrtFast
  by_cases h0 : n = 0
  · subst h0; rfl
  · have hbeq : Nat.beq n 0 = false := by cases n with | zero => contradiction | succ _ => rfl
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    set s := natSqrtNewton 80 n (natSqrtInit 64 n 1)
    split_ifs with h
    · simp only [Bool.and_eq_true, Nat.ble_eq] at h
      have hle1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have hlt1 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : s + 1 ≤ Nat.sqrt n := hlt
        have h2 : (s + 1) * (s + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
        omega
      · have h1 : Nat.sqrt n + 1 ≤ s := hgt
        have h2 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ s * s := Nat.mul_le_mul h1 h1
        omega
    · rfl

private def iboxPow33Fast (a : IBox) : IBox :=
  let p1 := a.mulFast (IBox.ofInt 1)
  let p2 := p1.mulFast p1
  let p4 := p2.mulFast p2
  let p8 := p4.mulFast p4
  let p16 := p8.mulFast p8
  let p32 := p16.mulFast p16
  a.mulFast p32

private lemma iboxPow33Fast_eq (a : IBox) : iboxPow33Fast a = a.pow 33 := by
  have h1 : a.pow 1 = a.mul (IBox.ofInt 1) := by conv_lhs => unfold IBox.pow; simp [IBox.pow]
  have h2 : a.pow 2 = (a.pow 1).mul (a.pow 1) := by conv_lhs => unfold IBox.pow; simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
  have h4 : a.pow 4 = (a.pow 2).mul (a.pow 2) := by conv_lhs => unfold IBox.pow; simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
  have h8 : a.pow 8 = (a.pow 4).mul (a.pow 4) := by conv_lhs => unfold IBox.pow; simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
  have h16 : a.pow 16 = (a.pow 8).mul (a.pow 8) := by conv_lhs => unfold IBox.pow; simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
  have h32 : a.pow 32 = (a.pow 16).mul (a.pow 16) := by conv_lhs => unfold IBox.pow; simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
  have h33 : a.pow 33 = a.mul (a.pow 32) := by
    conv_lhs => unfold IBox.pow
    exact if_neg (by decide : ¬ ((32 + 1) % 2 = 0))
  rw [h33, h32, h16, h8, h4, h2, h1]
  unfold iboxPow33Fast
  simp only [IBox.mulFast_eq]

private def cboxPow33Fast (a : CBox) : CBox :=
  let p1 := a.mulFast (CBox.ofIBox (IBox.ofInt 1))
  let p2 := p1.mulFast p1
  let p4 := p2.mulFast p2
  let p8 := p4.mulFast p4
  let p16 := p8.mulFast p8
  let p32 := p16.mulFast p16
  a.mulFast p32

private lemma cboxPow33Fast_eq (a : CBox) : cboxPow33Fast a = a.pow 33 := by
  have h1 : a.pow 1 = a.mul (CBox.ofIBox (IBox.ofInt 1)) := by conv_lhs => unfold CBox.pow; simp [CBox.pow]
  have h2 : a.pow 2 = (a.pow 1).mul (a.pow 1) := by conv_lhs => unfold CBox.pow; simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
  have h4 : a.pow 4 = (a.pow 2).mul (a.pow 2) := by conv_lhs => unfold CBox.pow; simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
  have h8 : a.pow 8 = (a.pow 4).mul (a.pow 4) := by conv_lhs => unfold CBox.pow; simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
  have h16 : a.pow 16 = (a.pow 8).mul (a.pow 8) := by conv_lhs => unfold CBox.pow; simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
  have h32 : a.pow 32 = (a.pow 16).mul (a.pow 16) := by conv_lhs => unfold CBox.pow; simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
  have h33 : a.pow 33 = a.mul (a.pow 32) := by
    conv_lhs => unfold CBox.pow
    exact if_neg (by decide : ¬ ((32 + 1) % 2 = 0))
  rw [h33, h32, h16, h8, h4, h2, h1]
  unfold cboxPow33Fast
  simp only [CBox.mulFast_eq]

/-- Kernel-fast drop-in replacement for `cboxPowCentered z 33` (zero `Nat.sqrt` / `WellFounded.fix`). -/
def cboxPowCentered33Fast (z : CBox) : CBox :=
  let mx : ℤ := (z.re.lo + z.re.hi) / 2
  let my : ℤ := (z.im.lo + z.im.hi) / 2
  let z0 : CBox := ⟨⟨mx, mx⟩, ⟨my, my⟩⟩
  let dx : ℤ := intMaxFast (z.re.hi - mx) (mx - z.re.lo)
  let dy : ℤ := intMaxFast (z.im.hi - my) (my - z.im.lo)
  let r : ℤ := ((natSqrtFast (dx.toNat * dx.toNat + dy.toNat * dy.toNat) + 1 : ℕ) : ℤ)
  let normZ0 : ℤ := ((natSqrtFast (mx.natAbs * mx.natAbs + my.natAbs * my.natAbs) + 1 : ℕ) : ℤ)
  let pZ0 := cboxPow33Fast z0
  let err := ((iboxPow33Fast (IBox.mk (normZ0 + r) (normZ0 + r))).sub (iboxPow33Fast (IBox.mk normZ0 normZ0))).hi
  pZ0.widen err

lemma cboxPowCentered33Fast_eq (z : CBox) : cboxPowCentered33Fast z = cboxPowCentered z 33 := by
  unfold cboxPowCentered33Fast cboxPowCentered
  simp only [natSqrtFast_eq, cboxPow33Fast_eq, iboxPow33Fast_eq]

/-- Fast equivalent of `evalPsiMat10Tight` using precomputed `pairTuples39Lit`. -/
def evalPsiMat10Fast (Q : List CBox) : List (List CBox) :=
  let zeroC := CBox.ofIBox (IBox.ofInt 0)
  let p0 := Q.getD 0 zeroC
  let p0_33 := cboxPowCentered33Fast p0
  let p0_0 := CBox.ofIBox (IBox.ofInt 1)
  let p0_1 := p0_0.mulFast p0
  let p0_2 := p0_1.mulFast p0
  let p0_3 := p0_2.mulFast p0
  let p0_4 := p0_3.mulFast p0
  let p0_5 := p0_4.mulFast p0
  let p0_6 := p0_5.mulFast p0
  let p0Pow : ℕ → CBox
    | 0 => p0_0 | 1 => p0_1 | 2 => p0_2 | 3 => p0_3 | 4 => p0_4 | 5 => p0_5 | _ => p0_6
  (List.finRange 11).map (fun s₁ =>
    let row := pairTuples39Lit.getD s₁.1 []
    (List.finRange 11).map (fun s₂ =>
      let acc := (row.getD s₂.1 []).foldl (fun a p =>
        let prod := p.2.foldl (fun q e => q.mulFast (Q.getD e zeroC)) (CBox.ofIBox (IBox.ofInt (p.1 : ℤ)))
        a.add (prod.mulFast (p0Pow (6 - p.2.length)))) zeroC
      (acc.mulFast p0_33).divNat (10 ^ (trialAngularDeg s₁ + trialAngularDeg s₂))))

lemma evalPsiMat10Fast_eq (Q : List CBox) :
    evalPsiMat10Fast Q = evalPsiMat10Tight Q := by
  unfold evalPsiMat10Fast evalPsiMat10Tight
  dsimp only
  rw [cboxPowCentered33Fast_eq]
  refine List.map_congr_left (fun s₁ _ => ?_)
  refine List.map_congr_left (fun s₂ _ => ?_)
  rw [pairTuples39Lit_getD s₁ s₂]
  refine congrArg (fun x : CBox => CBox.divNat (CBox.mulFast x _) _) ?_
  refine congrArg (fun f => List.foldl f _ _) ?_
  funext a p
  refine congrArg (fun x : CBox => CBox.add a (CBox.mulFast _ x)) ?_
  rcases 6 - p.2.length with _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- Fast equivalent of `evalRBlockPowListBoxTight2` that reuses block-invariant
`uRe`, `expRcBa`, and `scaledMoms`. -/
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

/-- Fast equivalent of `evalBlockMChunk10Tight` that uses precomputed `pairTuples39Lit`
and hoists all block-invariant precomputations out of the frequency loop. -/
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
    let psiMat := evalPsiMat10Fast Q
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
  rw [evalPsiMat10Fast_eq, evalRBlockPowListBoxFast_eq, evalHankelBlockBoxFast_eq]


private lemma ibox_add_assoc (a b c : IBox) : (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c; unfold IBox.add; simp [Int.add_assoc]

private lemma ibox_zero_add (a : IBox) : (IBox.ofInt 0).add a = a := by
  cases a; unfold IBox.add IBox.ofInt; simp

private lemma foldl_ibox_add_shift {α : Type*} (f : α → IBox) :
    ∀ (xs : List α) (init : IBox),
      xs.foldl (fun acc x => acc.add (f x)) init =
      init.add (xs.foldl (fun acc x => acc.add (f x)) (IBox.ofInt 0))
  | [], init => by
      cases init; unfold IBox.add IBox.ofInt; simp
  | x :: xs, init => by
      simp only [List.foldl_cons]
      rw [foldl_ibox_add_shift f xs (init.add (f x)),
          foldl_ibox_add_shift f xs ((IBox.ofInt 0).add (f x)),
          ibox_zero_add, ibox_add_assoc]

lemma evalBlockMChunk10Fast_append (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pBox : Fin 11 → List IBox) (err : Fin 11 → ℤ)
    (ms₁ ms₂ : List (ℕ × List CBox)) :
    evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err (ms₁ ++ ms₂) =
    (evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err ms₁).add
      (evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err ms₂) := by
  unfold evalBlockMChunk10Fast
  dsimp only
  rw [List.foldl_append]
  exact foldl_ibox_add_shift _ ms₂ _

lemma evalBlockMChunk10Fast_lo_ge_8 (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pBox : Fin 11 → List IBox) (err : Fin 11 → ℤ)
    (ms c0 c1 c2 c3 c4 c5 c6 c7 : List (ℕ × List CBox))
    (hsplit : ms = c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7)
    (l0 l1 l2 l3 l4 l5 l6 l7 target : ℤ)
    (h0 : decide (l0 ≤ (evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err c0).lo) = true)
    (h1 : decide (l1 ≤ (evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err c1).lo) = true)
    (h2 : decide (l2 ≤ (evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err c2).lo) = true)
    (h3 : decide (l3 ≤ (evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err c3).lo) = true)
    (h4 : decide (l4 ≤ (evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err c4).lo) = true)
    (h5 : decide (l5 ≤ (evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err c5).lo) = true)
    (h6 : decide (l6 ≤ (evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err c6).lo) = true)
    (h7 : decide (l7 ≤ (evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err c7).lo) = true)
    (hsum : decide (target ≤ l0 + l1 + l2 + l3 + l4 + l5 + l6 + l7) = true) :
    decide (target ≤ (evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err ms).lo) = true := by
  rw [hsplit]
  simp only [decide_eq_true_eq] at h0 h1 h2 h3 h4 h5 h6 h7 hsum ⊢
  simp only [evalBlockMChunk10Fast_append, IBox.add]
  omega


/-- Fast equivalent of `evalDiffBlockMChunk10Tight` that uses precomputed `pairTuples39Lit`
and hoists all block-invariant precomputations out of the frequency loop. -/
def evalDiffBlockMChunk10Fast (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pABox pBBox : Fin 11 → List IBox) (errA errB : Fin 11 → ℤ)
    (ms : List (ℕ × List CBox)) : IBox :=
  let sps := shiftedPowSums a b rc P
  let uRe := IBox.ofRat (7 * (W : ℤ)) 20000
  let expRcBa := (toIBox2 (IBox2.expSplit2 (7 * (rc : ℤ)) 20000)).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ))
  let scaledMoms := (List.range (2 * L + Nt)).map (fun k => IBox.ofRat (sps.getD k 0) ((W : ℤ) ^ k))
  let pAList := (List.finRange 11).map pABox
  let eAList := (List.finRange 11).map errA
  let kMaxAList := (List.finRange 11).map (fun s => ((pAList.getD s.1 []).map IBox.absHi).sum + eAList.getD s.1 0)
  let e12MatA := (List.finRange 11).map (fun s₁ =>
    (List.finRange 11).map (fun s₂ =>
      ((IBox.mk 0 (eAList.getD s₁.1 0)).mulFast (IBox.mk 0 (kMaxAList.getD s₂.1 0))).add
        ((IBox.mk 0 (kMaxAList.getD s₁.1 0)).mulFast (IBox.mk 0 (eAList.getD s₂.1 0)))))
  let pBList := (List.finRange 11).map pBBox
  let eBList := (List.finRange 11).map errB
  let kMaxBList := (List.finRange 11).map (fun s => ((pBList.getD s.1 []).map IBox.absHi).sum + eBList.getD s.1 0)
  let e12MatB := (List.finRange 11).map (fun s₁ =>
    (List.finRange 11).map (fun s₂ =>
      ((IBox.mk 0 (eBList.getD s₁.1 0)).mulFast (IBox.mk 0 (kMaxBList.getD s₂.1 0))).add
        ((IBox.mk 0 (kMaxBList.getD s₁.1 0)).mulFast (IBox.mk 0 (eBList.getD s₂.1 0)))))
  let maskAbs := IBox.mk 0 maskBox.absHi
  let geomBox := geomSumPosBox a b
  ms.foldl (fun acc pair =>
    let m := pair.1
    let Q := pair.2
    let psiMat := evalPsiMat10Fast Q
    let EBox := evalRBlockPowListBoxFast W L Nt m rc uRe expRcBa scaledMoms
    let termA := evalHankelBlockBoxFast L maskBox maskAbs geomBox pAList e12MatA (psiMatLookup psiMat) EBox
    let termB := evalHankelBlockBoxFast L maskBox maskAbs geomBox pBList e12MatB (psiMatLookup psiMat) EBox
    let term := termA.sub termB
    let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
    acc.add (coeff.mulFast term.re)) (IBox.ofInt 0)

lemma evalDiffBlockMChunk10Fast_eq (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pABox pBBox : Fin 11 → List IBox) (errA errB : Fin 11 → ℤ)
    (ms : List (ℕ × List CBox)) :
    evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB ms =
    evalDiffBlockMChunk10Tight a b rc W L Nt P maskBox pABox pBBox errA errB ms := by
  unfold evalDiffBlockMChunk10Fast evalDiffBlockMChunk10Tight evalHankelDiffBlockBox
  dsimp only
  refine foldl_congr_mem ms _ _ (fun acc pair _ => ?_) _
  rw [evalPsiMat10Fast_eq, evalRBlockPowListBoxFast_eq, evalHankelBlockBoxFast_eq, evalHankelBlockBoxFast_eq]

lemma evalDiffBlockMChunk10Fast_append (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pABox pBBox : Fin 11 → List IBox) (errA errB : Fin 11 → ℤ)
    (ms₁ ms₂ : List (ℕ × List CBox)) :
    evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB (ms₁ ++ ms₂) =
    (evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB ms₁).add
      (evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB ms₂) := by
  unfold evalDiffBlockMChunk10Fast
  dsimp only
  rw [List.foldl_append]
  exact foldl_ibox_add_shift _ ms₂ _

lemma evalDiffBlockMChunk10Fast_lo_ge_8 (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (pABox pBBox : Fin 11 → List IBox) (errA errB : Fin 11 → ℤ)
    (ms c0 c1 c2 c3 c4 c5 c6 c7 : List (ℕ × List CBox))
    (hsplit : ms = c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7)
    (l0 l1 l2 l3 l4 l5 l6 l7 target : ℤ)
    (h0 : decide (l0 ≤ (evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB c0).lo) = true)
    (h1 : decide (l1 ≤ (evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB c1).lo) = true)
    (h2 : decide (l2 ≤ (evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB c2).lo) = true)
    (h3 : decide (l3 ≤ (evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB c3).lo) = true)
    (h4 : decide (l4 ≤ (evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB c4).lo) = true)
    (h5 : decide (l5 ≤ (evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB c5).lo) = true)
    (h6 : decide (l6 ≤ (evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB c6).lo) = true)
    (h7 : decide (l7 ≤ (evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB c7).lo) = true)
    (hsum : decide (target ≤ l0 + l1 + l2 + l3 + l4 + l5 + l6 + l7) = true) :
    decide (target ≤ (evalDiffBlockMChunk10Fast a b rc W L Nt P maskBox pABox pBBox errA errB ms).lo) = true := by
  rw [hsplit]
  simp only [decide_eq_true_eq] at h0 h1 h2 h3 h4 h5 h6 h7 hsum ⊢
  simp only [evalDiffBlockMChunk10Fast_append, IBox.add]
  omega


private lemma shellKernelPolyBox30_congr (s : Fin 11) (rc W : ℕ)
    {f g : ℕ → List IBox30} (hfg : ∀ q < 13, f q = g q) :
    shellKernelPolyBox30 s rc W f = shellKernelPolyBox30 s rc W g := by
  unfold shellKernelPolyBox30
  dsimp only
  have hq : ∀ a,
      (List.range 13).foldl (fun qAcc q =>
        let c := shellKernelCoeff s a q
        if c == 0 then qAcc
        else p30Add qAcc (p30Scale (IBox30.ofRat c 10000000000) (f q))) [] =
      (List.range 13).foldl (fun qAcc q =>
        let c := shellKernelCoeff s a q
        if c == 0 then qAcc
        else p30Add qAcc (p30Scale (IBox30.ofRat c 10000000000) (g q))) [] := fun a =>
    foldl_congr_mem (List.range 13) _ _ (fun qAcc q hq => by rw [hfg q (List.mem_range.mp hq)]) []
  have hfold := foldl_congr_mem (List.range 7)
    (fun (st : List IBox30 × List IBox30) a =>
      let qSum := (List.range 13).foldl (fun qAcc q =>
        let c := shellKernelCoeff s a q
        if c == 0 then qAcc
        else p30Add qAcc (p30Scale (IBox30.ofRat c 10000000000) (f q))) []
      (p30Add st.1 (p30Mul st.2 qSum),
       p30Mul st.2 [IBox30.ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656),
                    IBox30.ofRat ((W : ℤ) * 2742997) 258046918656]))
    (fun (st : List IBox30 × List IBox30) a =>
      let qSum := (List.range 13).foldl (fun qAcc q =>
        let c := shellKernelCoeff s a q
        if c == 0 then qAcc
        else p30Add qAcc (p30Scale (IBox30.ofRat c 10000000000) (g q))) []
      (p30Add st.1 (p30Mul st.2 qSum),
       p30Mul st.2 [IBox30.ofRat (5 * (2 * (rc : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656),
                    IBox30.ofRat ((W : ℤ) * 2742997) 258046918656]))
    (fun st a _ => by dsimp only; rw [hq a]) ([], [IBox30.ofInt 1])
  exact congrArg Prod.fst hfold

private lemma shellKernelErrAcc_congr (s : Fin 11) (bm : IBox30)
    {f g : ℕ → ℤ} (hfg : ∀ q < 13, f q = g q) :
    shellKernelErrAcc s bm f = shellKernelErrAcc s bm g := by
  unfold shellKernelErrAcc
  refine foldl_congr_mem (List.range 7) _ _ (fun acc k _ => ?_) _
  have hinner :
      (List.range 13).foldl (fun acc2 q =>
        let c := shellKernelCoeff s k q
        let cAbs : ℤ := if c < 0 then -c else c
        acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (f q)))) (IBox30.ofInt 0) =
      (List.range 13).foldl (fun acc2 q =>
        let c := shellKernelCoeff s k q
        let cAbs : ℤ := if c < 0 then -c else c
        acc2.add ((IBox30.ofRat cAbs 10000000000).mulFast (IBox30.mk 0 (g q)))) (IBox30.ofInt 0) :=
    foldl_congr_mem (List.range 13) _ _ (fun acc2 q hq => by rw [hfg q (List.mem_range.mp hq)]) _
  dsimp only
  rw [hinner]

private def faulhaberTable30 (W : ℕ) : List (List IBox30) :=
  (List.range 26).map (fun k => faulhaberScaled30 k W)

private def prefixIntegratePoly30Fast (mp0 : IBox30) (W : ℕ) (faul : List (List IBox30))
    (cs : List IBox30) : List IBox30 :=
  let wBox := IBox30.ofInt (W : ℤ)
  (List.range cs.length).foldl (fun acc k =>
    let ck := cs.getD k (IBox30.ofInt 0)
    p30Add acc (p30Scale (wBox.mulFast ck) (faul.getD k []))) [mp0]

private lemma prefixIntegratePoly30Fast_eq (mp0 : IBox30) (W : ℕ) (cs : List IBox30)
    (hlen : cs.length ≤ 26) :
    prefixIntegratePoly30Fast mp0 W (faulhaberTable30 W) cs = prefixIntegratePoly30 mp0 W cs := by
  unfold prefixIntegratePoly30Fast prefixIntegratePoly30 faulhaberTable30
  dsimp only
  refine foldl_congr_mem (List.range cs.length) _ _ (fun acc k hk => ?_) _
  have hk' : k < 26 := by have := List.mem_range.mp hk; omega
  rw [range_map_getD 26 _ _ hk']

private def midPowTable30Aux (lin : List IBox30) : ℕ → List IBox30 → List (List IBox30)
  | 0, _ => []
  | n + 1, cur => cur :: midPowTable30Aux lin n (p30Mul cur lin)

private lemma midPowTable30Aux_getD (lin : List IBox30) :
    ∀ (n q : ℕ) (cur : List IBox30), q < n →
      (midPowTable30Aux lin n cur).getD q [] = midPowPoly30Aux lin q cur
  | 0, _, _, h => by omega
  | n + 1, 0, cur, _ => rfl
  | n + 1, q + 1, cur, h => by
      simp only [midPowTable30Aux, List.getD_cons_succ, midPowPoly30Aux]
      exact midPowTable30Aux_getD lin n q (p30Mul cur lin) (by omega)

private def midPowTable30 (N₀ W : ℕ) : List (List IBox30) :=
  let t0 := IBox30.ofRat ((2 * (N₀ : ℤ) + 1) * 2742997) (2 * 258046918656)
  let wh := IBox30.ofRat ((W : ℤ) * 2742997) 258046918656
  midPowTable30Aux [t0, wh] 13 [IBox30.ofInt 1]

private lemma midPowTable30_getD (N₀ W q : ℕ) (hq : q < 13) :
    (midPowTable30 N₀ W).getD q [] = midPowPoly30 N₀ W q :=
  midPowTable30Aux_getD _ 13 q _ hq

private def ibox30PowTableAux (a : IBox30) : ℕ → IBox30 → List IBox30
  | 0, _ => []
  | n + 1, cur => cur :: ibox30PowTableAux a n (cur.mulFast a)

private lemma ibox30PowTableAux_getD (a : IBox30) :
    ∀ (n q k : ℕ), q < n →
      (ibox30PowTableAux a n (a.pow k)).getD q (IBox30.ofInt 0) = a.pow (k + q)
  | 0, _, _, h => by omega
  | n + 1, 0, k, _ => by simp [ibox30PowTableAux]
  | n + 1, q + 1, k, h => by
      simp only [ibox30PowTableAux, List.getD_cons_succ]
      have h1 : (a.pow k).mulFast a = a.pow (k + 1) := rfl
      rw [h1, ibox30PowTableAux_getD a n q (k + 1) (by omega)]
      congr 1; omega

private def ibox30PowTable13 (a : IBox30) : List IBox30 :=
  ibox30PowTableAux a 13 (IBox30.ofInt 1)

private lemma ibox30PowTable13_getD (a : IBox30) (q : ℕ) (hq : q < 13) :
    (ibox30PowTable13 a).getD q (IBox30.ofInt 0) = a.pow q := by
  have h := ibox30PowTableAux_getD a 13 q 0 hq
  simpa [ibox30PowTable13, IBox30.pow] using h

private def margLtCRadialList30 (mpRow : List IBox30) (N₀ N₁ X rc W_r : ℕ) :
    List (List IBox30 × ℤ) :=
  let W_b := N₁ - N₀
  let tm := IBox30.ofRat 2742997 258046918656
  let pProf := p30Scale tm (profPoly30 N₀ W_b 26)
  let eProf := (tm.mulFast (profPolyErr30 N₀ W_b 26)).hi
  let midPows := midPowTable30 N₀ W_b
  let midEnd := IBox30.ofRat ((2 * ((N₀ + W_b : ℕ) : ℤ) + 1) * 2742997) (2 * 258046918656)
  let midEndPows := ibox30PowTable13 midEnd
  let faul := faulhaberTable30 W_b
  let c0 := IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (N₀ : ℤ)) (W_b : ℤ)
  let c1 := IBox30.ofRat (-(W_r : ℤ)) (W_b : ℤ)
  let wBox := IBox30.ofInt (W_b : ℤ)
  (List.range 13).map (fun q =>
    let mp0 := mpRow.getD q (IBox30.ofInt 0)
    let pMid := midPows.getD q []
    let full := p30Mul pProf pMid
    let cs := full.take 26
    let truncHi := p30TruncErrHi full 26
    let eBox := ((IBox30.mk 0 eProf).mulFast (midEndPows.getD q (IBox30.ofInt 0))).add (IBox30.mk 0 truncHi)
    let errHi := (wBox.mulFast eBox).hi
    let pref := prefixIntegratePoly30Fast mp0 W_b faul cs
    (p30ComposeAffine pref c0 c1, errHi))

private lemma margLtCRadialList30_getD (mpRow : List IBox30) (N₀ N₁ X rc W_r q : ℕ) (hq : q < 13) :
    (margLtCRadialList30 mpRow N₀ N₁ X rc W_r).getD q ([], 0) =
      (margPrefOnRadialBox30 (mpRow.getD q (IBox30.ofInt 0)) N₀ N₁ X rc W_r (margLtCBlockPoly30 N₀ (N₁ - N₀) q).1,
       (margLtCBlockPoly30 N₀ (N₁ - N₀) q).2) := by
  unfold margLtCRadialList30 margPrefOnRadialBox30 margLtCBlockPoly30
  dsimp only
  rw [range_map_getD 13 _ _ hq, midPowTable30_getD _ _ q hq, ibox30PowTable13_getD _ q hq]
  rw [prefixIntegratePoly30Fast_eq _ _ _ (by simp [List.length_take])]

private def margMidRadialList30 (mpRow : List IBox30) (C_sh N₀ N₁ X rc W_r : ℕ) (logA : IBox30) :
    List (List IBox30 × ℤ) :=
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
  let midPows := midPowTable30 N₀ W_b
  let faul := faulhaberTable30 W_b
  let c0 := IBox30.ofRat ((X : ℤ) - (rc : ℤ) - (N₀ : ℤ)) (W_b : ℤ)
  let c1 := IBox30.ofRat (-(W_r : ℤ)) (W_b : ℤ)
  let wBox := IBox30.ofInt (W_b : ℤ)
  (List.range 13).map (fun q =>
    let mp0 := mpRow.getD q (IBox30.ofInt 0)
    let pMid := midPows.getD q []
    let tot := p30ProdTrunc rp.1 pMid rp.2 0 26
    let errHi := (wBox.mulFast (IBox30.mk 0 tot.2)).hi
    let pref := prefixIntegratePoly30Fast mp0 W_b faul tot.1
    (p30ComposeAffine pref c0 c1, errHi))

private lemma margMidRadialList30_getD (mpRow : List IBox30) (C_sh N₀ N₁ X rc W_r : ℕ) (logA : IBox30)
    (q : ℕ) (hq : q < 13) :
    (margMidRadialList30 mpRow C_sh N₀ N₁ X rc W_r logA).getD q ([], 0) =
      (margPrefOnRadialBox30 (mpRow.getD q (IBox30.ofInt 0)) N₀ N₁ X rc W_r (margMidBlockPoly30 C_sh N₀ (N₁ - N₀) logA q).1,
       (margMidBlockPoly30 C_sh N₀ (N₁ - N₀) logA q).2) := by
  unfold margMidRadialList30 margPrefOnRadialBox30 margMidBlockPoly30
  dsimp only
  rw [range_map_getD 13 _ _ hq, midPowTable30_getD _ _ q hq]
  rw [prefixIntegratePoly30Fast_eq _ _ _ (by unfold p30ProdTrunc; simp [List.length_take])]

private def mpRadialEvalList30 (shId tag idx X rc W_r : ℕ) : List (List IBox30 × ℤ) :=
  if tag == 0 then
    List.replicate 13 ([IBox30.ofInt 0], 0)
  else if tag == 1 then
    let blk := margPrefCommonBlocks.getD idx (0, 0)
    let mpRow := mpCommonEnds30.getD idx []
    margLtCRadialList30 mpRow blk.1 blk.2 X rc W_r
  else if tag == 2 then
    let C_sh := shellCapOfId shId
    let blk := (shellTailBlocks30 shId).getD idx (0, 0, 0, 0)
    let mpRow := (shellTailEnds30 shId).getD idx []
    if blk.2.1 ≤ C_sh then
      margLtCRadialList30 mpRow blk.1 blk.2.1 X rc W_r
    else
      margMidRadialList30 mpRow C_sh blk.1 blk.2.1 X rc W_r (IBox30.mk blk.2.2.1 blk.2.2.2)
  else
    let mpRow := mpTailEnds30_2.getD 14 []
    (List.range 13).map (fun q => ([mpRow.getD q (IBox30.ofInt 0)], 125000000000000000000000000000))

private lemma mpRadialEvalList30_getD (shId tag idx X rc W_r q : ℕ) (hq : q < 13) :
    (mpRadialEvalList30 shId tag idx X rc W_r).getD q ([], 0) =
      mpRadialEval30 shId tag idx X rc W_r q := by
  unfold mpRadialEvalList30 mpRadialEval30
  by_cases h0 : (tag == 0) = true
  · simp only [h0, ↓reduceIte, List.getD_eq_getElem, List.length_replicate, hq, List.getElem_replicate]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (tag == 1) = true
    · simp only [h1, ↓reduceIte]
      exact margLtCRadialList30_getD _ _ _ _ _ _ q hq
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (tag == 2) = true
      · simp only [h2, ↓reduceIte]
        split_ifs with hle
        · exact margLtCRadialList30_getD _ _ _ _ _ _ q hq
        · exact margMidRadialList30_getD _ _ _ _ _ _ _ _ q hq
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        rw [range_map_getD 13 _ _ hq]

/-- Materialized `List`-based equivalent of `shellPolyTruncBox`: hoists `profPoly30`, `faulhaberScaled30`,
`midPowPoly30`, and `pRho` out of `q < 13` so each endpoint evaluates them only once instead of 13 times. -/
def shellPolyTruncBoxData (shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L : ℕ) :
    List (List IBox × ℤ × ℤ) :=
  let bList := mpRadialEvalList30 shId tagB idxB B_sh rc W_r
  let aList := mpRadialEvalList30 shId tagA idxA A_sh rc W_r
  let mpDiffs : List (List IBox30 × ℤ) :=
    (List.range 13).map (fun q =>
      let bRes := bList.getD q ([], 0)
      let aRes := aList.getD q ([], 0)
      (p30Sub bRes.1 aRes.1, bRes.2 + aRes.2))
  let uA := IBox30.ofRat (5 * (2 * (a : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let uB := IBox30.ofRat (5 * (2 * (b : ℤ) + 39) * 2742997 - 9 * 258046918656) (10 * 258046918656)
  let bm : IBox30 := ⟨0, intMaxFast uA.absHi uB.absHi⟩
  (List.finRange 11).map (fun s =>
    let p := shellKernelPolyBox30 s rc W_r (fun q => (mpDiffs.getD q ([], 0)).1)
    let pBox := ((p.take L).map IBox30.toIBox) ++ List.replicate (L - p.length) (IBox.ofInt 0)
    let err := IBox30.errToIBox ((shellKernelErrAcc s bm (fun q => (mpDiffs.getD q ([], 0)).2)).hi +
      p30TruncErrHi p L)
    let kMax := (pBox.map IBox.absHi).sum + err
    (pBox, err, kMax))

lemma shellPolyTruncBoxData_len (shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L : ℕ) :
    (shellPolyTruncBoxData shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).length = 11 := by
  simp [shellPolyTruncBoxData]

lemma shellPolyTruncBoxData_getD (shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L : ℕ) (s : Fin 11) :
    (shellPolyTruncBoxData shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).getD s.1 ([], 0, 0) =
      ((shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).1 s,
       (shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).2.1 s,
       (shellPolyTruncBox shId A_sh B_sh tagA idxA tagB idxB a b rc W_r L).2.2 s) := by
  unfold shellPolyTruncBoxData shellPolyTruncBox
  dsimp only
  rw [finRange11_map_getD]
  have hmp1 : ∀ q < 13,
      (((List.range 13).map (fun q =>
        let bRes := (mpRadialEvalList30 shId tagB idxB B_sh rc W_r).getD q ([], 0)
        let aRes := (mpRadialEvalList30 shId tagA idxA A_sh rc W_r).getD q ([], 0)
        (p30Sub bRes.1 aRes.1, bRes.2 + aRes.2))).getD q ([], 0)).1 =
      p30Sub (mpRadialEval30 shId tagB idxB B_sh rc W_r q).1
             (mpRadialEval30 shId tagA idxA A_sh rc W_r q).1 := fun q hq => by
    rw [range_map_getD 13 _ _ hq, mpRadialEvalList30_getD _ _ _ _ _ _ q hq, mpRadialEvalList30_getD _ _ _ _ _ _ q hq]
  have hmp2 : ∀ q < 13,
      (((List.range 13).map (fun q =>
        let bRes := (mpRadialEvalList30 shId tagB idxB B_sh rc W_r).getD q ([], 0)
        let aRes := (mpRadialEvalList30 shId tagA idxA A_sh rc W_r).getD q ([], 0)
        (p30Sub bRes.1 aRes.1, bRes.2 + aRes.2))).getD q ([], 0)).2 =
      (mpRadialEval30 shId tagB idxB B_sh rc W_r q).2 +
      (mpRadialEval30 shId tagA idxA A_sh rc W_r q).2 := fun q hq => by
    rw [range_map_getD 13 _ _ hq, mpRadialEvalList30_getD _ _ _ _ _ _ q hq, mpRadialEvalList30_getD _ _ _ _ _ _ q hq]
  rw [shellKernelPolyBox30_congr s rc W_r hmp1, shellKernelErrAcc_congr s _ hmp2]

def addKernelPolyData (A B : List (List IBox × ℤ × ℤ)) : List (List IBox × ℤ × ℤ) :=
  List.zipWith (fun x y => (List.zipWith IBox.add x.1 y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)) A B

lemma addKernelPolyData_len {A B : List (List IBox × ℤ × ℤ)} (hA : A.length = 11) (hB : B.length = 11) :
    (addKernelPolyData A B).length = 11 := by
  simp [addKernelPolyData, hA, hB]

lemma addKernelPolyData_getD {A B : List (List IBox × ℤ × ℤ)}
    (hA : A.length = 11) (hB : B.length = 11) (s : Fin 11) :
    (addKernelPolyData A B).getD s.1 ([], 0, 0) =
      (List.zipWith IBox.add (A.getD s.1 ([], 0, 0)).1 (B.getD s.1 ([], 0, 0)).1,
       (A.getD s.1 ([], 0, 0)).2.1 + (B.getD s.1 ([], 0, 0)).2.1,
       (A.getD s.1 ([], 0, 0)).2.2 + (B.getD s.1 ([], 0, 0)).2.2) := by
  have hsA : s.1 < A.length := by omega
  have hsB : s.1 < B.length := by omega
  have hsZ : s.1 < (addKernelPolyData A B).length := by simp [addKernelPolyData, hA, hB, s.2]
  rw [List.getD_eq_getElem _ _ hsZ, List.getD_eq_getElem _ _ hsA, List.getD_eq_getElem _ _ hsB]
  simp [addKernelPolyData]

def k01PolyBoxData (t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L : ℕ) :
    List (List IBox × ℤ × ℤ) :=
  addKernelPolyData
    (shellPolyTruncBoxData 0 0 89197 t0A i0A t0B i0B a b rc W L)
    (shellPolyTruncBoxData 1 89197 95599 t1A i1A t1B i1B a b rc W L)

lemma k01PolyBoxData_len (t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L : ℕ) :
    (k01PolyBoxData t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L).length = 11 :=
  addKernelPolyData_len (shellPolyTruncBoxData_len ..) (shellPolyTruncBoxData_len ..)

lemma k01PolyBoxData_getD (t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L : ℕ) (s : Fin 11) :
    (k01PolyBoxData t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L).getD s.1 ([], 0, 0) =
      ((k01PolyBox t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L).1 s,
       (k01PolyBox t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L).2.1 s,
       (k01PolyBox t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L).2.2 s) := by
  unfold k01PolyBoxData k01PolyBox addKernelPoly
  rw [addKernelPolyData_getD (shellPolyTruncBoxData_len ..) (shellPolyTruncBoxData_len ..) s]
  rw [shellPolyTruncBoxData_getD, shellPolyTruncBoxData_getD]

def k012PolyBoxData (t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ) :
    List (List IBox × ℤ × ℤ) :=
  addKernelPolyData
    (k01PolyBoxData t0A i0A t0B i0B t1A i1A t1B i1B a b rc W L)
    (shellPolyTruncBoxData 2 95599 98264 t2A i2A t2B i2B a b rc W L)

lemma k012PolyBoxData_len (t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ) :
    (k012PolyBoxData t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L).length = 11 :=
  addKernelPolyData_len (k01PolyBoxData_len ..) (shellPolyTruncBoxData_len ..)

lemma k012PolyBoxData_getD (t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L : ℕ) (s : Fin 11) :
    (k012PolyBoxData t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L).getD s.1 ([], 0, 0) =
      ((k012PolyBox t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L).1 s,
       (k012PolyBox t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L).2.1 s,
       (k012PolyBox t0A i0A t0B i0B t1A i1A t1B i1B t2A i2A t2B i2B a b rc W L).2.2 s) := by
  unfold k012PolyBoxData k012PolyBox addKernelPoly
  rw [addKernelPolyData_getD (k01PolyBoxData_len ..) (shellPolyTruncBoxData_len ..) s]
  rw [k01PolyBoxData_getD, shellPolyTruncBoxData_getD]

/-- Structural-recursion `powSumRec` (zero `WellFounded.fix` in kernel). -/
private def powSumRecFast (P : ℕ) : ℕ → ℕ → List ℕ
  | 0, L => powSumRec P L
  | fuel + 1, L =>
      match L with
      | 0 => List.replicate (P + 1) 0
      | L' + 1 =>
          let n := L' + 1
          if Nat.beq (n % 2) 0 then
            powSumStep P (n / 2) (powSumRecFast P fuel (n / 2))
          else
            powSumAddOne P (n - 1) (powSumRecFast P fuel (n - 1))

private lemma powSumRecFast_eq (P : ℕ) : ∀ fuel L, powSumRecFast P fuel L = powSumRec P L
  | 0, _ => rfl
  | fuel + 1, 0 => by unfold powSumRecFast; conv_rhs => unfold powSumRec; rfl
  | fuel + 1, L' + 1 => by
      unfold powSumRecFast
      conv_rhs => unfold powSumRec
      dsimp only
      rw [Nat.add_sub_cancel, powSumRecFast_eq P fuel ((L' + 1) / 2), powSumRecFast_eq P fuel L']
      by_cases h : (L' + 1) % 2 = 0
      · simp [h]
      · simp [h]

def shiftedPowSumsFast (a b jc P : ℕ) : List ℤ :=
  let ps := powSumRecFast P 25 (b - a)
  let delta : ℤ := (a : ℤ) - (jc : ℤ)
  (List.range (P + 1)).map (fun p =>
    (List.range (p + 1)).foldl
      (fun acc r => acc + (Nat.choose p r : ℤ) * (delta ^ (p - r)) * ((ps.getD r 0 : ℕ) : ℤ)) 0)

lemma shiftedPowSumsFast_eq (a b jc P : ℕ) :
    shiftedPowSumsFast a b jc P = shiftedPowSums a b jc P := by
  unfold shiftedPowSumsFast shiftedPowSums
  rw [powSumRecFast_eq]

/-- Structural-recursion `IBox2.pow` (zero `WellFounded.fix` in kernel). -/
private def ibox2PowFast (a : IBox2) : ℕ → ℕ → IBox2
  | 0, n => a.pow n
  | fuel + 1, n =>
      match n with
      | 0 => IBox2.ofInt 1
      | 1 => a
      | k + 2 =>
          let h := ibox2PowFast a fuel ((k + 2) / 2)
          let sq := h.mulFast h
          if Nat.beq ((k + 2) % 2) 0 then sq else sq.mulFast a

private lemma ibox2PowFast_eq (a : IBox2) : ∀ fuel n, ibox2PowFast a fuel n = a.pow n
  | 0, _ => rfl
  | fuel + 1, 0 => by unfold ibox2PowFast; conv_rhs => unfold IBox2.pow; rfl
  | fuel + 1, 1 => by unfold ibox2PowFast; conv_rhs => unfold IBox2.pow; rfl
  | fuel + 1, k + 2 => by
      unfold ibox2PowFast
      conv_rhs => unfold IBox2.pow
      dsimp only
      rw [ibox2PowFast_eq a fuel ((k + 2) / 2)]
      by_cases h : (k + 2) % 2 = 0
      · simp [h]
      · simp [h]

def expSplit2Fast (num den : ℤ) : IBox2 :=
  let n : ℤ := (2 * num + den) / (2 * den)
  let r : ℤ := num - n * den
  let ep := (IBox2.ofRat r den).expPoly18
  if intLeB 0 n then
    (ibox2PowFast IBox2.e 20 n.toNat).mulFast ep
  else
    (ibox2PowFast IBox2.eInv 20 (-n).toNat).mulFast ep

lemma expSplit2Fast_eq (num den : ℤ) : expSplit2Fast num den = IBox2.expSplit2 num den := by
  unfold expSplit2Fast IBox2.expSplit2
  simp only [ibox2PowFast_eq]

private def evalRBlockPowListBoxFast2 (W L Nt m rc : ℕ) (r2 : IBox2) (uRe expRcBa : IBox)
    (scaledMoms : List IBox) : List CBox :=
  let zeroI := IBox.ofInt 0
  let cs := IBox2.cosSinOctant2 32768 (m * rc)
  let expRc : CBox := ⟨toIBox2 (r2.mulFast cs.1), toIBox2 (r2.mulFast cs.2.neg)⟩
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

private lemma evalRBlockPowListBoxFast2_eq (W L Nt m rc : ℕ) (uRe expRcBa : IBox)
    (scaledMoms : List IBox) :
    evalRBlockPowListBoxFast2 W L Nt m rc (expSplit2Fast (7 * (rc : ℤ)) 20000) uRe expRcBa scaledMoms =
    evalRBlockPowListBoxFast W L Nt m rc uRe expRcBa scaledMoms := by
  unfold evalRBlockPowListBoxFast2 evalRBlockPowListBoxFast cbExpPosConjRootTight2
  rw [expSplit2Fast_eq]

/-- Materialized `rData` version of `evalBlockMChunk10Fast` (zero `WellFounded.fix`). -/
def evalBlockMChunk10FastData (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (rData : List (List IBox × ℤ × ℤ)) (ms : List (ℕ × List CBox)) : IBox :=
  let sps := shiftedPowSumsFast a b rc P
  let uRe := IBox.ofRat (7 * (W : ℤ)) 20000
  let r2 := expSplit2Fast (7 * (rc : ℤ)) 20000
  let expRcBa := (toIBox2 r2).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ))
  let scaledMoms := (List.range (2 * L + Nt)).map (fun k => IBox.ofRat (sps.getD k 0) ((W : ℤ) ^ k))
  let pList := rData.map Prod.fst
  let eList := rData.map (fun x => x.2.1)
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
    let psiMat := evalPsiMat10Fast Q
    let EBox := evalRBlockPowListBoxFast2 W L Nt m rc r2 uRe expRcBa scaledMoms
    let term := evalHankelBlockBoxFast L maskBox maskAbs geomBox pList e12Mat (psiMatLookup psiMat) EBox
    let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
    acc.add (coeff.mulFast term.re)) (IBox.ofInt 0)

lemma evalBlockMChunk10FastData_eq (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (rData : List (List IBox × ℤ × ℤ)) (pBox : Fin 11 → List IBox) (err kMax : Fin 11 → ℤ)
    (hlen : rData.length = 11)
    (hget : ∀ s : Fin 11, rData.getD s.1 ([], 0, 0) = (pBox s, err s, kMax s))
    (ms : List (ℕ × List CBox)) :
    evalBlockMChunk10FastData a b rc W L Nt P maskBox rData ms =
    evalBlockMChunk10Fast a b rc W L Nt P maskBox pBox err ms := by
  have hp : rData.map Prod.fst = (List.finRange 11).map pBox := by
    refine List.ext_getElem (by simp [hlen]) (fun i hi1 hi2 => ?_)
    have hi : i < 11 := by simp [hlen] at hi1; exact hi1
    have h := congrArg Prod.fst (hget ⟨i, hi⟩)
    rw [List.getD_eq_getElem _ _ (by omega)] at h
    simpa [List.getElem_map, List.getElem_finRange] using h
  have he : rData.map (fun x => x.2.1) = (List.finRange 11).map err := by
    refine List.ext_getElem (by simp [hlen]) (fun i hi1 hi2 => ?_)
    have hi : i < 11 := by simp [hlen] at hi1; exact hi1
    have h := congrArg (fun x : List IBox × ℤ × ℤ => x.2.1) (hget ⟨i, hi⟩)
    rw [List.getD_eq_getElem _ _ (by omega)] at h
    simpa [List.getElem_map, List.getElem_finRange] using h
  unfold evalBlockMChunk10FastData evalBlockMChunk10Fast
  dsimp only
  refine foldl_congr_mem ms _ _ (fun acc pair _ => ?_) _
  rw [evalRBlockPowListBoxFast2_eq, shiftedPowSumsFast_eq, expSplit2Fast_eq, hp, he]


structure BlockPrecomp where
  W : ℕ
  L : ℕ
  Nt : ℕ
  rc : ℕ
  maskBox : IBox
  maskAbs : IBox
  geomBox : IBox
  r2 : IBox2
  uRe : IBox
  expRcBa : IBox
  scaledMoms : List IBox
  pList : List (List IBox)
  e12Mat : List (List IBox)

def mkBlockPrecomp (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (rData : List (List IBox × ℤ × ℤ)) : BlockPrecomp :=
  let sps := shiftedPowSumsFast a b rc P
  let uRe := IBox.ofRat (7 * (W : ℤ)) 20000
  let r2 := expSplit2Fast (7 * (rc : ℤ)) 20000
  let expRcBa := (toIBox2 r2).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ))
  let scaledMoms := (List.range (2 * L + Nt)).map (fun k => IBox.ofRat (sps.getD k 0) ((W : ℤ) ^ k))
  let pList := rData.map Prod.fst
  let eList := rData.map (fun x => x.2.1)
  let kMaxList := (List.finRange 11).map (fun s => ((pList.getD s.1 []).map IBox.absHi).sum + eList.getD s.1 0)
  let e12Mat := (List.finRange 11).map (fun s₁ =>
    (List.finRange 11).map (fun s₂ =>
      ((IBox.mk 0 (eList.getD s₁.1 0)).mulFast (IBox.mk 0 (kMaxList.getD s₂.1 0))).add
        ((IBox.mk 0 (kMaxList.getD s₁.1 0)).mulFast (IBox.mk 0 (eList.getD s₂.1 0)))))
  { W := W, L := L, Nt := Nt, rc := rc, maskBox := maskBox,
    maskAbs := IBox.mk 0 maskBox.absHi, geomBox := geomSumPosBox a b,
    r2 := r2, uRe := uRe, expRcBa := expRcBa, scaledMoms := scaledMoms,
    pList := pList, e12Mat := e12Mat }

private def evalOneBlockAtFreq (b : BlockPrecomp) (m : ℕ) (psiGet : Fin 11 → Fin 11 → CBox) : IBox :=
  let EBox := evalRBlockPowListBoxFast2 b.W b.L b.Nt m b.rc b.r2 b.uRe b.expRcBa b.scaledMoms
  let term := evalHankelBlockBoxFast b.L b.maskBox b.maskAbs b.geomBox b.pList b.e12Mat psiGet EBox
  let coeff := if m == 0 then IBox.ofInt 1 else IBox.ofInt 2
  coeff.mulFast term.re

/-- Loop-interchanged evaluator: computes `evalPsiMat10Fast` ONCE per frequency and shares it
across all blocks in `blks`. -/
def evalBlocksByFreqFast (blks : List BlockPrecomp) (ms : List (ℕ × List CBox)) : List IBox :=
  ms.foldl (fun accs pair =>
    let m := pair.1
    let psiMat := evalPsiMat10Fast pair.2
    let psiGet := psiMatLookup psiMat
    List.zipWith (fun acc b => acc.add (evalOneBlockAtFreq b m psiGet)) accs blks)
    (List.replicate blks.length (IBox.ofInt 0))

private lemma evalBlocksByFreqFast_aux (blks : List BlockPrecomp)
    (ms : List (ℕ × List CBox)) (accs : List IBox) (hacc : accs.length = blks.length)
    (k : ℕ) (hk : k < blks.length) :
    (ms.foldl (fun accs pair =>
      let m := pair.1
      let psiMat := evalPsiMat10Fast pair.2
      let psiGet := psiMatLookup psiMat
      List.zipWith (fun acc b => acc.add (evalOneBlockAtFreq b m psiGet)) accs blks) accs).getD k (IBox.ofInt 0) =
    ms.foldl (fun acc pair =>
      let m := pair.1
      let psiMat := evalPsiMat10Fast pair.2
      let psiGet := psiMatLookup psiMat
      acc.add (evalOneBlockAtFreq (blks[k]'hk) m psiGet)) (accs.getD k (IBox.ofInt 0)) := by
  induction ms generalizing accs with
  | nil => rfl
  | cons pair rest ih =>
      simp only [List.foldl_cons]
      have hlen : (List.zipWith (fun acc b => acc.add (evalOneBlockAtFreq b pair.1 (psiMatLookup (evalPsiMat10Fast pair.2)))) accs blks).length = blks.length := by
        simp [List.length_zipWith, hacc]
      rw [ih _ hlen]
      congr 1
      have hk1 : k < accs.length := by omega
      have hk2 : k < (List.zipWith (fun acc b => acc.add (evalOneBlockAtFreq b pair.1 (psiMatLookup (evalPsiMat10Fast pair.2)))) accs blks).length := by omega
      rw [List.getD_eq_getElem _ _ hk2, List.getElem_zipWith, List.getD_eq_getElem _ _ hk1]

lemma evalBlocksByFreqFast_len (blks : List BlockPrecomp) (ms : List (ℕ × List CBox)) :
    (evalBlocksByFreqFast blks ms).length = blks.length := by
  unfold evalBlocksByFreqFast
  have haux : ∀ (xs : List (ℕ × List CBox)) (accs : List IBox),
      accs.length = blks.length →
      (xs.foldl (fun accs pair =>
        let m := pair.1
        let psiMat := evalPsiMat10Fast pair.2
        let psiGet := psiMatLookup psiMat
        List.zipWith (fun acc b => acc.add (evalOneBlockAtFreq b m psiGet)) accs blks) accs).length = blks.length := by
    intro xs
    induction xs with
    | nil => intro accs h; exact h
    | cons pair rest ih =>
        intro accs h
        simp only [List.foldl_cons]
        exact ih _ (by simp [List.length_zipWith, h])
  exact haux ms _ (by simp)

lemma evalBlocksByFreqFast_getD (blks : List BlockPrecomp) (ms : List (ℕ × List CBox))
    (k : ℕ) (hk : k < blks.length) :
    (evalBlocksByFreqFast blks ms).getD k (IBox.ofInt 0) =
    ms.foldl (fun acc pair =>
      acc.add (evalOneBlockAtFreq (blks[k]'hk) pair.1 (psiMatLookup (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0) := by
  unfold evalBlocksByFreqFast
  rw [evalBlocksByFreqFast_aux blks ms _ (by simp) k hk]
  simp [List.getD_eq_getElem, hk]

lemma evalBlockMChunk10FastData_eq_fold (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (rData : List (List IBox × ℤ × ℤ)) (ms : List (ℕ × List CBox)) :
    evalBlockMChunk10FastData a b rc W L Nt P maskBox rData ms =
    ms.foldl (fun acc pair =>
      acc.add (evalOneBlockAtFreq (mkBlockPrecomp a b rc W L Nt P maskBox rData) pair.1
        (psiMatLookup (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0) :=
  rfl

end PrimeGap186PhysicalIntegralBounds
