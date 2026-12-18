import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapScale2
import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertPsiMR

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

def pascalStep (row : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (0 :: row) (row ++ [0])

def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pascalStep (pascalRow n)

lemma pascalRow_len : ∀ n, (pascalRow n).length = n + 1
  | 0 => rfl
  | n + 1 => by
      simp [pascalRow, pascalStep, List.length_zipWith, pascalRow_len n]

lemma pascalRow_getD : ∀ n k, (pascalRow n).getD k 0 = Nat.choose n k
  | 0, 0 => rfl
  | 0, k + 1 => rfl
  | n + 1, k => by
      by_cases hk : k ≤ n + 1
      · have hlen : k < (pascalRow (n + 1)).length := by rw [pascalRow_len]; omega
        rw [List.getD_eq_getElem _ _ hlen]
        simp only [pascalRow, pascalStep, List.getElem_zipWith]
        cases k with
        | zero =>
            have h0 : 0 < (pascalRow n).length := by rw [pascalRow_len]; omega
            rw [List.getElem_cons_zero, List.getElem_append_left h0]
            have h1 := pascalRow_getD n 0
            rw [List.getD_eq_getElem _ _ h0] at h1
            simp [h1]
        | succ k' =>
            rw [List.getElem_cons_succ]
            have h1 := pascalRow_getD n k'
            have h1_lt : k' < (pascalRow n).length := by rw [pascalRow_len]; omega
            rw [List.getD_eq_getElem _ _ h1_lt] at h1
            rw [h1]
            by_cases hk' : k' + 1 < (pascalRow n).length
            · rw [List.getElem_append_left hk']
              have h2 := pascalRow_getD n (k' + 1)
              rw [List.getD_eq_getElem _ _ hk'] at h2
              rw [h2, Nat.choose_succ_succ]
            · have heq : k' + 1 = (pascalRow n).length := by rw [pascalRow_len] at hk' ⊢; omega
              rw [List.getElem_append_right (by omega)]
              have hsub : k' + 1 - (pascalRow n).length = 0 := by omega
              simp only [hsub, List.getElem_singleton, add_zero]
              have hkn : k' = n := by rw [pascalRow_len] at heq; omega
              subst hkn; simp
      · have hge : (pascalRow (n + 1)).length ≤ k := by rw [pascalRow_len]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def pascalTableAux : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | m + 1, row => row :: pascalTableAux m (pascalStep row)

lemma pascalTableAux_getD : ∀ m n row, n < m →
    (pascalTableAux m row).getD n [] = (pascalStep^[n]) row
  | 0, _, _, h => by omega
  | m + 1, 0, row, _ => rfl
  | m + 1, n + 1, row, h => by
      simp only [pascalTableAux, List.getD_cons_succ, Function.iterate_succ_apply]
      exact pascalTableAux_getD m n (pascalStep row) (by omega)

lemma pascalStep_iter (n : ℕ) : (pascalStep^[n]) [1] = pascalRow n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

def pascalTable (N : ℕ) : List (List ℕ) := pascalTableAux (N + 1) [1]

lemma pascalTable_getD {N n k : ℕ} (hn : n ≤ N) :
    ((pascalTable N).getD n []).getD k 0 = Nat.choose n k := by
  unfold pascalTable
  rw [pascalTableAux_getD (N + 1) n [1] (by omega), pascalStep_iter, pascalRow_getD]

private def faulhaberScaled30Fast (row : List ℕ) (k W : ℕ) : List IBox30 :=
  let zero := IBox30.ofInt 0
  (List.range (k + 2)).map (fun deg =>
    if deg == 0 then zero
    else
      let r := k + 1 - deg
      let br := bernoulliRatTable.getD r (0, 1)
      let num := ((row.getD r 0 : ℕ) : ℤ) * br.1
      let den := ((k + 1 : ℕ) : ℤ) * br.2 * ((W : ℤ) ^ r)
      if num == 0 then zero else IBox30.ofRat num den)

private lemma faulhaberScaled30Fast_eq {k W : ℕ} (hk : k < 26) :
    faulhaberScaled30Fast ((pascalTable 26).getD (k + 1) []) k W = faulhaberScaled30 k W := by
  unfold faulhaberScaled30Fast faulhaberScaled30
  refine List.map_congr_left (fun deg _ => ?_)
  dsimp only
  rw [pascalTable_getD (by omega : k + 1 ≤ 26)]

private def faulhaberTable30 (W : ℕ) : List (List IBox30) :=
  let pt := pascalTable 26
  (List.range 26).map (fun k => faulhaberScaled30Fast (pt.getD (k + 1) []) k W)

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
  rw [range_map_getD 26 _ _ hk', faulhaberScaled30Fast_eq hk']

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

def powSumStepFast (pt : List (List ℕ)) (P k : ℕ) (prev : List ℕ) : List ℕ :=
  (List.range (P + 1)).map (fun p =>
    let cur := prev.getD p 0
    let row := pt.getD p []
    let shifted := (List.range (p + 1)).foldl
      (fun acc r => acc + row.getD r 0 * (k ^ (p - r)) * (prev.getD r 0)) 0
    cur + shifted)

lemma powSumStepFast_eq (P k : ℕ) (prev : List ℕ) :
    powSumStepFast (pascalTable P) P k prev = powSumStep P k prev := by
  unfold powSumStepFast powSumStep
  refine List.map_congr_left (fun p hp => ?_)
  have hp' : p ≤ P := by have := List.mem_range.mp hp; omega
  dsimp only
  congr 1
  refine foldl_congr_mem (List.range (p + 1)) _ _ (fun acc r _ => ?_) 0
  rw [pascalTable_getD hp']

/-- Structural-recursion `powSumRec` (zero `WellFounded.fix` and zero `Nat.choose` in kernel). -/
def powSumRecFast (pt : List (List ℕ)) (P : ℕ) : ℕ → ℕ → List ℕ
  | 0, L => powSumRec P L
  | fuel + 1, L =>
      match L with
      | 0 => List.replicate (P + 1) 0
      | L' + 1 =>
          let n := L' + 1
          if Nat.beq (n % 2) 0 then
            powSumStepFast pt P (n / 2) (powSumRecFast pt P fuel (n / 2))
          else
            powSumAddOne P (n - 1) (powSumRecFast pt P fuel (n - 1))

lemma powSumRecFast_eq (P : ℕ) : ∀ fuel L, powSumRecFast (pascalTable P) P fuel L = powSumRec P L
  | 0, _ => rfl
  | fuel + 1, 0 => by unfold powSumRecFast; conv_rhs => unfold powSumRec; rfl
  | fuel + 1, L' + 1 => by
      unfold powSumRecFast
      conv_rhs => unfold powSumRec
      dsimp only
      rw [Nat.add_sub_cancel, powSumRecFast_eq P fuel ((L' + 1) / 2), powSumRecFast_eq P fuel L', powSumStepFast_eq]
      by_cases h : (L' + 1) % 2 = 0
      · simp [h]
      · simp [h]

def shiftedPowSumsFast (a b jc P : ℕ) : List ℤ :=
  let pt := pascalTable P
  let ps := powSumRecFast pt P 25 (b - a)
  let delta : ℤ := (a : ℤ) - (jc : ℤ)
  (List.range (P + 1)).map (fun p =>
    let row := pt.getD p []
    (List.range (p + 1)).foldl
      (fun acc r => acc + ((row.getD r 0 : ℕ) : ℤ) * (delta ^ (p - r)) * ((ps.getD r 0 : ℕ) : ℤ)) 0)

lemma shiftedPowSumsFast_eq (a b jc P : ℕ) :
    shiftedPowSumsFast a b jc P = shiftedPowSums a b jc P := by
  unfold shiftedPowSumsFast shiftedPowSums
  dsimp only
  rw [powSumRecFast_eq]
  refine List.map_congr_left (fun p hp => ?_)
  have hp' : p ≤ P := by have := List.mem_range.mp hp; omega
  refine foldl_congr_mem (List.range (p + 1)) _ _ (fun acc r _ => ?_) 0
  rw [pascalTable_getD hp']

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
  simp [hk]

lemma evalBlockMChunk10FastData_eq_fold (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (rData : List (List IBox × ℤ × ℤ)) (ms : List (ℕ × List CBox)) :
    evalBlockMChunk10FastData a b rc W L Nt P maskBox rData ms =
    ms.foldl (fun acc pair =>
      acc.add (evalOneBlockAtFreq (mkBlockPrecomp a b rc W L Nt P maskBox rData) pair.1
        (psiMatLookup (evalPsiMat10Fast pair.2)))) (IBox.ofInt 0) :=
  rfl

/-! ## Delayed-Scaling Midpoint-Radius Pure-Z Engine (`MidRadEngine`) -/

section MidRadEngine

private def iScaleNat : ℕ := 1000000000000000000

private lemma iScaleNat_pos : 0 < iScaleNat := by unfold iScaleNat; decide

private lemma iScaleNat_cast_int : (iScaleNat : ℤ) = iScale := rfl

private lemma iScaleNat_cast_real : (iScaleNat : ℝ) = (iScale : ℝ) := by
  unfold iScaleNat iScale; norm_num

private lemma mr_mem_mk_zero_hi {hi : ℤ} (hhi : 0 ≤ hi) :
    (IBox.mk 0 hi).mem ((hi : ℝ) / (iScale : ℝ)) :=
  ⟨by simpa using div_nonneg (by exact_mod_cast hhi) iScale_pos.le, le_refl _⟩

private lemma mr_polyMem_getElem : ∀ {A : List IBox} {a : List ℝ} (h : PolyMem A a) (k : ℕ) (hk : k < A.length),
    (A[k]'hk).mem (a[k]'(by rw [← h.length_eq]; exact hk))
  | [], [], _, _, hk => by simp at hk
  | _ :: _, _ :: _, h, 0, _ => h.1
  | _ :: _, _ :: _, h, k + 1, hk => mr_polyMem_getElem h.2 k (by simpa using hk)

private lemma mr_evalPoly_abs_le_absHi_sum : ∀ {A : List IBox} {a : List ℝ}, PolyMem A a →
    ∀ {u : ℝ}, |u| ≤ 1 → |evalPoly a u| ≤ ((A.map IBox.absHi).sum : ℝ) / (iScale : ℝ)
  | [], [], _, _, _ => by simp [evalPoly]
  | _ :: _, c :: cs, h, u, hu => by
      simp only [evalPoly, List.map_cons, List.sum_cons, Int.cast_add, add_div]
      have h1 : |c + u * evalPoly cs u| ≤ |c| + |u| * |evalPoly cs u| := by
        rw [← abs_mul]; exact abs_add_le _ _
      have h2 : |u| * |evalPoly cs u| ≤ |evalPoly cs u| :=
        mul_le_of_le_one_left (abs_nonneg _) hu
      exact h1.trans (add_le_add (IBox.abs_le_absHi h.1) (h2.trans (mr_evalPoly_abs_le_absHi_sum h.2 hu)))

private lemma mr_sum_range_list_real (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

def intAbsFast (z : ℤ) : ℤ := if z < 0 then -z else z

private lemma intAbsFast_eq (z : ℤ) : (intAbsFast z : ℝ) = |(z : ℝ)| := by
  unfold intAbsFast
  split_ifs with h
  · rw [abs_of_neg (by exact_mod_cast h)]; push_cast; rfl
  · rw [abs_of_nonneg (show (0 : ℝ) ≤ (z : ℝ) from by exact_mod_cast (show (0 : ℤ) ≤ z by omega))]

private lemma intAbsFast_nonneg (z : ℤ) : 0 ≤ intAbsFast z := by
  unfold intAbsFast; split_ifs <;> omega

def iboxMid (x : IBox) : ℤ := fdivNat (x.lo + x.hi) 2
def iboxRad (x : IBox) : ℤ := cdivNat (x.hi - x.lo + 1) 2

private lemma fdivNat_le_real (a : ℤ) {d : ℕ} (hd : 0 < d) :
    ((fdivNat a d : ℤ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  rw [fdivNat_eq_ediv a hd]
  have h := intDivFloor_le a (by exact_mod_cast hd : (0 : ℤ) < (d : ℤ))
  simpa [intDivFloor] using h

private lemma real_le_cdivNat (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((cdivNat a d : ℤ) : ℝ) := by
  rw [cdivNat_eq_intDivCeil a hd]
  have h := le_intDivCeil a (by exact_mod_cast hd : (0 : ℤ) < (d : ℤ))
  simpa using h

private lemma iboxMid_rad_bounds {x : IBox} {v : ℝ} (h : x.mem v) :
    |v - (iboxMid x : ℝ) / (iScale : ℝ)| ≤ (iboxRad x : ℝ) / (iScale : ℝ) ∧ 0 ≤ iboxRad x := by
  have hlo_hi : x.lo ≤ x.hi := by
    have h1 : (x.lo : ℝ) / (iScale : ℝ) ≤ (x.hi : ℝ) / (iScale : ℝ) := h.1.trans h.2
    rw [div_le_div_iff_of_pos_right iScale_pos] at h1
    exact_mod_cast h1
  have hm_eq : iboxMid x = (x.lo + x.hi) / 2 := fdivNat_eq_ediv _ (by decide)
  have hr_eq : iboxRad x = -((-(x.hi - x.lo + 1)) / 2) := by
    unfold iboxRad; rw [cdivNat_eq_intDivCeil _ (by decide)]; rfl
  have h1 : iboxMid x - iboxRad x ≤ x.lo := by omega
  have h2 : x.hi ≤ iboxMid x + iboxRad x := by omega
  have hr_nn : 0 ≤ iboxRad x := by omega
  refine ⟨abs_sub_le_iff.mpr ⟨?_, ?_⟩, hr_nn⟩
  · have h2r : (x.hi : ℝ) / (iScale : ℝ) ≤ ((iboxMid x + iboxRad x : ℤ) : ℝ) / (iScale : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h2) iScale_pos.le
    push_cast at h2r; rw [add_div] at h2r; linarith [h.2]
  · have h1r : ((iboxMid x - iboxRad x : ℤ) : ℝ) / (iScale : ℝ) ≤ (x.lo : ℝ) / (iScale : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h1) iScale_pos.le
    push_cast at h1r; rw [sub_div] at h1r; linarith [h.1]

private lemma ibox_of_scaled_err {v : ℝ} {val err : ℤ} {D : ℕ} (hD : 0 < D)
    (h : |v - (val : ℝ) / ((iScale : ℝ) * (D : ℝ))| ≤ (err : ℝ) / ((iScale : ℝ) * (D : ℝ))) :
    (IBox.mk (fdivNat (val - err) D) (cdivNat (val + err) D)).mem v := by
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hSD : (0 : ℝ) < (iScale : ℝ) * (D : ℝ) := mul_pos iScale_pos hDr
  have habs := abs_sub_le_iff.mp h
  constructor
  · have hf := fdivNat_le_real (val - err) hD
    have hf2 : ((fdivNat (val - err) D : ℤ) : ℝ) / (iScale : ℝ) ≤
        ((val - err : ℤ) : ℝ) / ((iScale : ℝ) * (D : ℝ)) := by
      calc ((fdivNat (val - err) D : ℤ) : ℝ) / (iScale : ℝ)
          ≤ (((val - err : ℤ) : ℝ) / (D : ℝ)) / (iScale : ℝ) :=
            div_le_div_of_nonneg_right hf iScale_pos.le
        _ = ((val - err : ℤ) : ℝ) / ((iScale : ℝ) * (D : ℝ)) := by
            rw [div_div, mul_comm (D : ℝ)]
    push_cast at hf2; rw [sub_div] at hf2; linarith [habs.2]
  · have hc := real_le_cdivNat (val + err) hD
    have hc2 : ((val + err : ℤ) : ℝ) / ((iScale : ℝ) * (D : ℝ)) ≤
        ((cdivNat (val + err) D : ℤ) : ℝ) / (iScale : ℝ) := by
      calc ((val + err : ℤ) : ℝ) / ((iScale : ℝ) * (D : ℝ))
          = (((val + err : ℤ) : ℝ) / (D : ℝ)) / (iScale : ℝ) := by
            rw [div_div, mul_comm (D : ℝ)]
        _ ≤ ((cdivNat (val + err) D : ℤ) : ℝ) / (iScale : ℝ) :=
            div_le_div_of_nonneg_right hc iScale_pos.le
    push_cast at hc2; rw [add_div] at hc2; linarith [habs.1]

private lemma two_factor_mr_err {a b : ℝ} {am ar bm br : ℤ}
    (ha : |a - (am : ℝ) / (iScale : ℝ)| ≤ (ar : ℝ) / (iScale : ℝ)) (har : 0 ≤ ar)
    (hb : |b - (bm : ℝ) / (iScale : ℝ)| ≤ (br : ℝ) / (iScale : ℝ)) (hbr : 0 ≤ br) :
    |a * b - ((am * bm : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ))| ≤
      ((ar * intAbsFast bm + intAbsFast am * br + ar * br : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
  set S : ℝ := (iScale : ℝ)
  have hS : 0 < S := iScale_pos
  set da : ℝ := a - (am : ℝ) / S
  set db : ℝ := b - (bm : ℝ) / S
  have hdecomp : a * b - ((am * bm : ℤ) : ℝ) / (S * S) =
      da * ((bm : ℝ) / S) + ((am : ℝ) / S) * db + da * db := by
    dsimp [da, db]; push_cast; field_simp [hS.ne']; ring
  rw [hdecomp]
  have htri : |da * ((bm : ℝ) / S) + ((am : ℝ) / S) * db + da * db| ≤
      |da| * (|(bm : ℝ)| / S) + (|(am : ℝ)| / S) * |db| + |da| * |db| := by
    have h1 := abs_add_le (da * ((bm : ℝ) / S) + ((am : ℝ) / S) * db) (da * db)
    have h2 := abs_add_le (da * ((bm : ℝ) / S)) (((am : ℝ) / S) * db)
    simp only [abs_mul, abs_div, abs_of_pos hS] at h1 h2
    linarith
  have h1 : |da| * (|(bm : ℝ)| / S) ≤ ((ar : ℝ) / S) * (|(bm : ℝ)| / S) :=
    mul_le_mul_of_nonneg_right ha (div_nonneg (abs_nonneg _) hS.le)
  have h2 : (|(am : ℝ)| / S) * |db| ≤ (|(am : ℝ)| / S) * ((br : ℝ) / S) :=
    mul_le_mul_of_nonneg_left hb (div_nonneg (abs_nonneg _) hS.le)
  have h3 : |da| * |db| ≤ ((ar : ℝ) / S) * ((br : ℝ) / S) :=
    mul_le_mul ha hb (abs_nonneg _) (div_nonneg (by exact_mod_cast har) hS.le)
  have hrhs : ((ar : ℝ) / S) * (|(bm : ℝ)| / S) + (|(am : ℝ)| / S) * ((br : ℝ) / S) +
      ((ar : ℝ) / S) * ((br : ℝ) / S) =
      ((ar * intAbsFast bm + intAbsFast am * br + ar * br : ℤ) : ℝ) / (S * S) := by
    push_cast; rw [intAbsFast_eq, intAbsFast_eq]; ring
  linarith

def dotInt2Aux : List ℤ → List ℤ → List ℤ → List ℤ → ℤ → ℤ → ℤ × ℤ
  | a :: as, ar :: ars, b :: bs, br :: brs, accV, accE =>
      dotInt2Aux as ars bs brs (accV + a * b)
        (accE + (ar * intAbsFast b + intAbsFast a * br + ar * br))
  | _, _, _, _, accV, accE => (accV, accE)

private lemma mem_dotInt2Aux (n : ℕ) :
    ∀ (as ars bs brs : List ℤ) (accV accE : ℤ) (x0 : ℝ) (f g : ℕ → ℝ),
      as.length = n → ars.length = n → bs.length = n → brs.length = n →
      |x0 - (accV : ℝ) / ((iScale : ℝ) * (iScale : ℝ))| ≤ (accE : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) →
      0 ≤ accE →
      (∀ i < n, |f i - (as.getD i 0 : ℝ) / (iScale : ℝ)| ≤ (ars.getD i 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ ars.getD i 0) →
      (∀ i < n, |g i - (bs.getD i 0 : ℝ) / (iScale : ℝ)| ≤ (brs.getD i 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ brs.getD i 0) →
      |(x0 + ∑ i ∈ Finset.range n, f i * g i) - ((dotInt2Aux as ars bs brs accV accE).1 : ℝ) / ((iScale : ℝ) * (iScale : ℝ))| ≤
        ((dotInt2Aux as ars bs brs accV accE).2 : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) ∧
      0 ≤ (dotInt2Aux as ars bs brs accV accE).2 := by
  induction n with
  | zero =>
      intro as ars bs brs accV accE x0 f g ha har hb hbr hacc hacc_nn _ _
      cases as <;> cases ars <;> cases bs <;> cases brs <;> simp_all [dotInt2Aux]
  | succ k ih =>
      intro as ars bs brs accV accE x0 f g ha har hb hbr hacc hacc_nn hf hg
      cases as with
      | nil => simp at ha
      | cons a atail =>
      cases ars with
      | nil => simp at har
      | cons ar artail =>
      cases bs with
      | nil => simp at hb
      | cons b btail =>
      cases brs with
      | nil => simp at hbr
      | cons br brtail =>
        simp only [dotInt2Aux]
        have hf0 := hf 0 (by omega)
        have hg0 := hg 0 (by omega)
        simp only [List.getD_cons_zero] at hf0 hg0
        have hstep := two_factor_mr_err hf0.1 hf0.2 hg0.1 hg0.2
        have hS2 : (0 : ℝ) < (iScale : ℝ) * (iScale : ℝ) := mul_pos iScale_pos iScale_pos
        have hacc' : |(x0 + f 0 * g 0) - ((accV + a * b : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ))| ≤
            ((accE + (ar * intAbsFast b + intAbsFast a * br + ar * br) : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
          have heq : (x0 + f 0 * g 0) - ((accV + a * b : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) =
              (x0 - (accV : ℝ) / ((iScale : ℝ) * (iScale : ℝ))) +
              (f 0 * g 0 - ((a * b : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ))) := by
            push_cast; ring
          rw [heq]
          refine (abs_add_le _ _).trans ?_
          have hr : ((accE + (ar * intAbsFast b + intAbsFast a * br + ar * br) : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) =
              (accE : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) +
              ((ar * intAbsFast b + intAbsFast a * br + ar * br : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
            push_cast; ring
          rw [hr]; exact add_le_add hacc hstep
        have hacc_nn' : 0 ≤ accE + (ar * intAbsFast b + intAbsFast a * br + ar * br) := by
          have h1 := intAbsFast_nonneg b
          have h2 := intAbsFast_nonneg a
          nlinarith [hf0.2, hg0.2]
        have hrec := ih atail artail btail brtail (accV + a * b)
          (accE + (ar * intAbsFast b + intAbsFast a * br + ar * br))
          (x0 + f 0 * g 0) (fun i => f (i + 1)) (fun i => g (i + 1))
          (by simpa using ha) (by simpa using har) (by simpa using hb) (by simpa using hbr)
          hacc' hacc_nn'
          (fun i hi => by simpa using hf (i + 1) (by omega))
          (fun i hi => by simpa using hg (i + 1) (by omega))
        rw [Finset.sum_range_succ']
        simpa [add_assoc, add_left_comm, add_comm] using hrec

def dotBoxMR (as ars bs brs : List ℤ) : IBox :=
  let p := dotInt2Aux as ars bs brs 0 0
  IBox.mk (fdivNat (p.1 - p.2) iScaleNat) (cdivNat (p.1 + p.2) iScaleNat)

private lemma mem_dotBoxMR {n : ℕ} {as ars bs brs : List ℤ} {f g : ℕ → ℝ}
    (ha : as.length = n) (har : ars.length = n) (hb : bs.length = n) (hbr : brs.length = n)
    (hf : ∀ i < n, |f i - (as.getD i 0 : ℝ) / (iScale : ℝ)| ≤ (ars.getD i 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ ars.getD i 0)
    (hg : ∀ i < n, |g i - (bs.getD i 0 : ℝ) / (iScale : ℝ)| ≤ (brs.getD i 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ brs.getD i 0) :
    (dotBoxMR as ars bs brs).mem (∑ i ∈ Finset.range n, f i * g i) := by
  have h := mem_dotInt2Aux n as ars bs brs 0 0 0 f g ha har hb hbr (by simp) (le_refl 0) hf hg
  rw [zero_add] at h
  have h1 := h.1
  rw [← iScaleNat_cast_real] at h1
  exact ibox_of_scaled_err iScaleNat_pos h1

def dotMidRadMR (as ars bs brs : List ℤ) : ℤ × ℤ :=
  let p := dotInt2Aux as ars bs brs 0 0
  (fdivNat p.1 iScaleNat, cdivNat p.2 iScaleNat + 1)

private lemma mem_dotMidRadMR {n : ℕ} {as ars bs brs : List ℤ} {f g : ℕ → ℝ}
    (ha : as.length = n) (har : ars.length = n) (hb : bs.length = n) (hbr : brs.length = n)
    (hf : ∀ i < n, |f i - (as.getD i 0 : ℝ) / (iScale : ℝ)| ≤ (ars.getD i 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ ars.getD i 0)
    (hg : ∀ i < n, |g i - (bs.getD i 0 : ℝ) / (iScale : ℝ)| ≤ (brs.getD i 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ brs.getD i 0) :
    let res := dotMidRadMR as ars bs brs
    |(∑ i ∈ Finset.range n, f i * g i) - (res.1 : ℝ) / (iScale : ℝ)| ≤ (res.2 : ℝ) / (iScale : ℝ) ∧
    0 ≤ res.2 := by
  have h := mem_dotInt2Aux n as ars bs brs 0 0 0 f g ha har hb hbr (by simp) (le_refl 0) hf hg
  rw [zero_add] at h
  set p := dotInt2Aux as ars bs brs 0 0
  have hS_nat : 0 < iScaleNat := iScaleNat_pos
  have hS_pos : (0 : ℝ) < (iScale : ℝ) := iScale_pos
  have hf_eq : fdivNat p.1 iScaleNat = p.1 / (iScale : ℤ) := by
    rw [fdivNat_eq_ediv p.1 hS_nat, iScaleNat_cast_int]
  have hdiv_lo : ((fdivNat p.1 iScaleNat : ℤ) : ℝ) ≤ (p.1 : ℝ) / (iScale : ℝ) := by
    have h1 := fdivNat_le_real p.1 hS_nat
    rwa [iScaleNat_cast_real] at h1
  have hdiv_hi : (p.1 : ℝ) / (iScale : ℝ) ≤ ((fdivNat p.1 iScaleNat : ℤ) : ℝ) + 1 := by
    rw [hf_eq, div_le_iff₀ hS_pos]
    have h1 : p.1 < (p.1 / (iScale : ℤ) + 1) * (iScale : ℤ) := by
      unfold iScale; omega
    have h1r : (p.1 : ℝ) ≤ (((p.1 / (iScale : ℤ) + 1) * (iScale : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1.le
    push_cast at h1r; linarith
  have hround : |(p.1 : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) - ((fdivNat p.1 iScaleNat : ℤ) : ℝ) / (iScale : ℝ)| ≤
      1 / (iScale : ℝ) := by
    rw [abs_sub_le_iff]
    constructor
    · have h1 := div_le_div_of_nonneg_right hdiv_hi hS_pos.le
      rw [div_div, add_div] at h1; linarith
    · have h1 := div_le_div_of_nonneg_right hdiv_lo hS_pos.le
      have h2 : (0 : ℝ) ≤ 1 / (iScale : ℝ) := div_nonneg zero_le_one hS_pos.le
      rw [div_div] at h1; linarith
  have hceil : (p.2 : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) ≤ ((cdivNat p.2 iScaleNat : ℤ) : ℝ) / (iScale : ℝ) := by
    have hc := real_le_cdivNat p.2 hS_nat
    rw [iScaleNat_cast_real] at hc
    have hc2 := div_le_div_of_nonneg_right hc hS_pos.le
    rwa [div_div] at hc2
  have hc_nn : 0 ≤ cdivNat p.2 iScaleNat + 1 := by
    have hc := real_le_cdivNat p.2 hS_nat
    rw [iScaleNat_cast_real] at hc
    have hp2 : (0 : ℝ) ≤ (p.2 : ℝ) / (iScale : ℝ) := div_nonneg (by exact_mod_cast h.2) hS_pos.le
    have hc0 : (0 : ℤ) ≤ cdivNat p.2 iScaleNat := by
      have : (0 : ℝ) ≤ (cdivNat p.2 iScaleNat : ℝ) := hp2.trans hc
      exact_mod_cast this
    omega
  refine ⟨?_, hc_nn⟩
  dsimp only [dotMidRadMR]
  have htri : |(∑ i ∈ Finset.range n, f i * g i) - ((fdivNat p.1 iScaleNat : ℤ) : ℝ) / (iScale : ℝ)| ≤
      |(∑ i ∈ Finset.range n, f i * g i) - (p.1 : ℝ) / ((iScale : ℝ) * (iScale : ℝ))| +
      |(p.1 : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) - ((fdivNat p.1 iScaleNat : ℤ) : ℝ) / (iScale : ℝ)| := by
    have heq : (∑ i ∈ Finset.range n, f i * g i) - ((fdivNat p.1 iScaleNat : ℤ) : ℝ) / (iScale : ℝ) =
        ((∑ i ∈ Finset.range n, f i * g i) - (p.1 : ℝ) / ((iScale : ℝ) * (iScale : ℝ))) +
        ((p.1 : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) - ((fdivNat p.1 iScaleNat : ℤ) : ℝ) / (iScale : ℝ)) := by ring
    rw [heq]; exact abs_add_le _ _
  have hrhs : (((cdivNat p.2 iScaleNat + 1 : ℤ) : ℝ) / (iScale : ℝ)) =
      ((cdivNat p.2 iScaleNat : ℤ) : ℝ) / (iScale : ℝ) + 1 / (iScale : ℝ) := by
    push_cast; rw [add_div]
  linarith [h.1, hround, hceil]

def dotIntOnlyAux : List ℤ → List ℤ → ℤ → ℤ
  | a :: as, b :: bs, acc => dotIntOnlyAux as bs (acc + a * b)
  | _, _, acc => acc

def listMaxAbsAux : List ℤ → ℤ → ℤ
  | [], acc => acc
  | x :: xs, acc =>
      let ax := intAbsFast x
      listMaxAbsAux xs (if acc < ax then ax else acc)

def listMaxAbs (xs : List ℤ) : ℤ := listMaxAbsAux xs 0

def listMaxNNAux : List ℤ → ℤ → ℤ
  | [], acc => acc
  | x :: xs, acc => listMaxNNAux xs (if acc < x then x else acc)

def listMaxNN (xs : List ℤ) : ℤ := listMaxNNAux xs 0

def dotMidFastMR (as bs : List ℤ) (sumAR sumAM maxBM maxBR : ℤ) : ℤ × ℤ :=
  let v := dotIntOnlyAux as bs 0
  let e := sumAR * maxBM + sumAM * maxBR
  (fdivNat v iScaleNat, cdivNat e iScaleNat + 1)

private lemma listMaxAbsAux_ge_init : ∀ (xs : List ℤ) (acc : ℤ), acc ≤ listMaxAbsAux xs acc
  | [], acc => le_refl _
  | x :: xs, acc => by
      unfold listMaxAbsAux
      have h1 : acc ≤ (if acc < intAbsFast x then intAbsFast x else acc) := by split_ifs <;> omega
      exact h1.trans (listMaxAbsAux_ge_init xs _)

private lemma listMaxAbsAux_ge_mem : ∀ (xs : List ℤ) (acc x : ℤ), x ∈ xs → intAbsFast x ≤ listMaxAbsAux xs acc
  | [], _, _, h => nomatch h
  | y :: ys, acc, x, hx => by
      unfold listMaxAbsAux
      rcases List.mem_cons.mp hx with rfl | hy
      · have h1 : intAbsFast x ≤ (if acc < intAbsFast x then intAbsFast x else acc) := by split_ifs <;> omega
        exact h1.trans (listMaxAbsAux_ge_init ys _)
      · exact listMaxAbsAux_ge_mem ys _ x hy

private lemma listMaxAbs_ge_mem {xs : List ℤ} {x : ℤ} (hx : x ∈ xs) : intAbsFast x ≤ listMaxAbs xs :=
  listMaxAbsAux_ge_mem xs 0 x hx

private lemma listMaxNNAux_ge_init : ∀ (xs : List ℤ) (acc : ℤ), acc ≤ listMaxNNAux xs acc
  | [], acc => le_refl _
  | x :: xs, acc => by
      unfold listMaxNNAux
      have h1 : acc ≤ (if acc < x then x else acc) := by split_ifs <;> omega
      exact h1.trans (listMaxNNAux_ge_init xs _)

private lemma listMaxNNAux_ge_mem : ∀ (xs : List ℤ) (acc x : ℤ), x ∈ xs → x ≤ listMaxNNAux xs acc
  | [], _, _, h => nomatch h
  | y :: ys, acc, x, hx => by
      unfold listMaxNNAux
      rcases List.mem_cons.mp hx with rfl | hy
      · have h1 : x ≤ (if acc < x then x else acc) := by split_ifs <;> omega
        exact h1.trans (listMaxNNAux_ge_init ys _)
      · exact listMaxNNAux_ge_mem ys _ x hy

private lemma listMaxNN_ge_mem {xs : List ℤ} {x : ℤ} (hx : x ∈ xs) : x ≤ listMaxNN xs :=
  listMaxNNAux_ge_mem xs 0 x hx

private lemma listMaxAbs_nonneg (xs : List ℤ) : 0 ≤ listMaxAbs xs :=
  listMaxAbsAux_ge_init xs 0

private lemma listMaxNN_nonneg (xs : List ℤ) : 0 ≤ listMaxNN xs :=
  listMaxNNAux_ge_init xs 0

private lemma dotInt2Aux_fst_eq :
    ∀ (as ars bs brs : List ℤ) (accV accE : ℤ),
      as.length = ars.length → as.length = bs.length → as.length = brs.length →
      (dotInt2Aux as ars bs brs accV accE).1 = dotIntOnlyAux as bs accV
  | [], [], [], [], _, _, _, _, _ => rfl
  | a :: as, ar :: ars, b :: bs, br :: brs, accV, accE, h1, h2, h3 => by
      simp only [dotInt2Aux, dotIntOnlyAux]
      exact dotInt2Aux_fst_eq as ars bs brs (accV + a * b) _ (by simpa using h1) (by simpa using h2) (by simpa using h3)
  | [], _ :: _, _, _, _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, _, _, _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, _, h2, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, h3 => by simp at h3
  | [], [], _ :: _, _, _, _, _, h2, _ => by simp at h2
  | [], [], [], _ :: _, _, _, _, _, h3 => by simp at h3

private lemma dotInt2Aux_snd_le :
    ∀ (as ars bs brs : List ℤ) (accV accE maxBM maxBR : ℤ),
      as.length = ars.length → as.length = bs.length → as.length = brs.length →
      (∀ ar ∈ ars, 0 ≤ ar) →
      (∀ b ∈ bs, intAbsFast b ≤ maxBM) →
      (∀ br ∈ brs, 0 ≤ br ∧ br ≤ maxBR) →
      (dotInt2Aux as ars bs brs accV accE).2 ≤
        accE + (ars.sum * maxBM + (List.zipWith (fun a ar => intAbsFast a + ar) as ars).sum * maxBR)
  | [], [], [], [], _, accE, _, _, _, _, _, _, _, _ => by simp [dotInt2Aux]
  | a :: as, ar :: ars, b :: bs, br :: brs, accV, accE, maxBM, maxBR, h1, h2, h3, har, hb, hbr => by
      simp only [dotInt2Aux, List.sum_cons, List.zipWith_cons_cons]
      have har0 : 0 ≤ ar := har ar (List.mem_cons_self ..)
      have hb0 : intAbsFast b ≤ maxBM := hb b (List.mem_cons_self ..)
      have hbr0 : 0 ≤ br ∧ br ≤ maxBR := hbr br (List.mem_cons_self ..)
      have hterm : ar * intAbsFast b + intAbsFast a * br + ar * br ≤
          ar * maxBM + (intAbsFast a + ar) * maxBR := by
        have h1' : ar * intAbsFast b ≤ ar * maxBM := mul_le_mul_of_nonneg_left hb0 har0
        have h2' : (intAbsFast a + ar) * br ≤ (intAbsFast a + ar) * maxBR :=
          mul_le_mul_of_nonneg_left hbr0.2 (add_nonneg (intAbsFast_nonneg a) har0)
        linarith
      have hrec := dotInt2Aux_snd_le as ars bs brs (accV + a * b)
        (accE + (ar * intAbsFast b + intAbsFast a * br + ar * br)) maxBM maxBR
        (by simpa using h1) (by simpa using h2) (by simpa using h3)
        (fun x hx => har x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx))
        (fun x hx => hbr x (List.mem_cons_of_mem _ hx))
      linarith
  | [], _ :: _, _, _, _, _, _, _, h1, _, _, _, _, _ => by simp at h1
  | _ :: _, [], _, _, _, _, _, _, h1, _, _, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h2, _, _, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, h3, _, _, _ => by simp at h3
  | [], [], _ :: _, _, _, _, _, _, _, h2, _, _, _, _ => by simp at h2
  | [], [], [], _ :: _, _, _, _, _, _, _, h3, _, _, _ => by simp at h3

private lemma cdivNat_mono {a b : ℤ} {D : ℕ} (hD : 0 < D) (h : a ≤ b) : cdivNat a D ≤ cdivNat b D := by
  rw [cdivNat_eq_intDivCeil a hD, cdivNat_eq_intDivCeil b hD]
  unfold intDivCeil
  exact Int.neg_le_neg (Int.ediv_le_ediv (Int.natCast_pos.mpr hD) (Int.neg_le_neg h))

private lemma mem_dotMidFastMR {n : ℕ} {as ars bs brs : List ℤ} {f g : ℕ → ℝ}
    (ha : as.length = n) (har : ars.length = n) (hb : bs.length = n) (hbr : brs.length = n)
    (hf : ∀ i < n, |f i - (as.getD i 0 : ℝ) / (iScale : ℝ)| ≤ (ars.getD i 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ ars.getD i 0)
    (hg : ∀ i < n, |g i - (bs.getD i 0 : ℝ) / (iScale : ℝ)| ≤ (brs.getD i 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ brs.getD i 0) :
    let res := dotMidFastMR as bs ars.sum (List.zipWith (fun a ar => intAbsFast a + ar) as ars).sum (listMaxAbs bs) (listMaxNN brs)
    |(∑ i ∈ Finset.range n, f i * g i) - (res.1 : ℝ) / (iScale : ℝ)| ≤ (res.2 : ℝ) / (iScale : ℝ) ∧
    0 ≤ res.2 := by
  have hmr := mem_dotMidRadMR ha har hb hbr hf hg
  have har_nn : ∀ ar ∈ ars, 0 ≤ ar := by
    intro ar hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
    have h := (hf i (by omega)).2
    rwa [List.getD_eq_getElem _ _ hi] at h
  have hbr_ok : ∀ br ∈ brs, 0 ≤ br ∧ br ≤ listMaxNN brs := by
    intro br hmem
    refine ⟨?_, listMaxNN_ge_mem hmem⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
    have h := (hg i (by omega)).2
    rwa [List.getD_eq_getElem _ _ hi] at h
  have hfst := dotInt2Aux_fst_eq as ars bs brs 0 0 (by omega) (by omega) (by omega)
  have hsnd := dotInt2Aux_snd_le as ars bs brs 0 0 (listMaxAbs bs) (listMaxNN brs)
    (by omega) (by omega) (by omega) har_nn (fun b hb => listMaxAbs_ge_mem hb) hbr_ok
  rw [zero_add] at hsnd
  have hcdiv : (dotMidRadMR as ars bs brs).2 ≤
      (dotMidFastMR as bs ars.sum (List.zipWith (fun a ar => intAbsFast a + ar) as ars).sum (listMaxAbs bs) (listMaxNN brs)).2 := by
    unfold dotMidRadMR dotMidFastMR
    dsimp only
    have := cdivNat_mono iScaleNat_pos hsnd
    omega
  have hfst_eq : (dotMidFastMR as bs ars.sum (List.zipWith (fun a ar => intAbsFast a + ar) as ars).sum (listMaxAbs bs) (listMaxNN brs)).1 =
      (dotMidRadMR as ars bs brs).1 := by
    unfold dotMidFastMR dotMidRadMR; dsimp only; rw [hfst]
  dsimp only
  rw [hfst_eq]
  refine ⟨hmr.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcdiv) iScale_pos.le), hmr.2.trans hcdiv⟩

def evalBlockFromBasisMR (z_jc : CBox) (mM mR bReM bReR bImM bImR : List ℤ) (err : ℤ) : CBox :=
  let dotRe := dotBoxMR mM mR bReM bReR
  let dotIm := dotBoxMR mM mR bImM bImR
  (z_jc.mulFast ⟨dotRe, dotIm⟩).widen err

private lemma mem_evalBlockFromBasisMR {a b jc W Nt : ℕ} (hW : 0 < W)
    (hdist : ∀ j ∈ Finset.Ico a b, |(j : ℝ) - (jc : ℝ)| ≤ (W : ℝ))
    {g : ℕ → ℝ} {w : ℂ} {z_jc : CBox} (hz : z_jc.mem (Complex.exp (w * (jc : ℂ))))
    {mM mR bReM bReR bImM bImR : List ℤ}
    (hmM : mM.length = Nt) (hmR : mR.length = Nt)
    (hbReM : bReM.length = Nt) (hbReR : bReR.length = Nt)
    (hbImM : bImM.length = Nt) (hbImR : bImR.length = Nt)
    (hmoms : ∀ n < Nt,
      |(∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n) - (mM.getD n 0 : ℝ) / (iScale : ℝ)| ≤
        (mR.getD n 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ mR.getD n 0)
    (hbRe : ∀ n < Nt,
      |(((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)).re) - (bReM.getD n 0 : ℝ) / (iScale : ℝ)| ≤
        (bReR.getD n 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ bReR.getD n 0)
    (hbIm : ∀ n < Nt,
      |(((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)).im) - (bImM.getD n 0 : ℝ) / (iScale : ℝ)| ≤
        (bImR.getD n 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ bImR.getD n 0)
    {err : ℤ}
    (herr : Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |g j|) *
      ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
      (err : ℝ) / (iScale : ℝ)) :
    (evalBlockFromBasisMR z_jc mM mR bReM bReR bImM bImR err).mem
      (∑ j ∈ Finset.Ico a b, (g j : ℂ) * Complex.exp (w * (j : ℂ))) := by
  have hdotRe := mem_dotBoxMR hmM hmR hbReM hbReR hmoms hbRe
  have hdotIm := mem_dotBoxMR hmM hmR hbImM hbImR hmoms hbIm
  have hdot : (⟨dotBoxMR mM mR bReM bReR, dotBoxMR mM mR bImM bImR⟩ : CBox).mem
      (∑ n ∈ Finset.range Nt, (w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ) *
        ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ)) := by
    constructor
    · convert hdotRe using 1
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      refine Finset.sum_congr rfl fun n _ => mul_comm _ _
    · convert hdotIm using 1
      simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun n _ => mul_comm _ _
  have hmul := CBox.mem_mulFast hz hdot
  have happrox : Complex.exp (w * (jc : ℂ)) *
      (∑ n ∈ Finset.range Nt, (w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ) *
        ((∑ j ∈ Finset.Ico a b, g j * (((j : ℝ) - (jc : ℝ)) / (W : ℝ)) ^ n : ℝ) : ℂ)) =
      ∑ j ∈ Finset.Ico a b, (g j : ℂ) *
        (Complex.exp (w * (jc : ℂ)) * ∑ n ∈ Finset.range Nt, (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n / (Nat.factorial n : ℂ)) := by
    rw [Finset.mul_sum]
    trans ∑ n ∈ Finset.range Nt, ∑ j ∈ Finset.Ico a b,
        Complex.exp (w * (jc : ℂ)) * ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ) *
          ((g j : ℂ) * ((((j : ℝ) - (jc : ℝ)) / (W : ℝ)) : ℂ) ^ n))
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have hWne : ((W : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hW)
      have hdiv : (w * (W : ℂ)) ^ n * ((((j : ℝ) - (jc : ℝ)) / (W : ℝ)) : ℂ) ^ n =
          (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n := by
        rw [← mul_pow]; congr 1; push_cast; field_simp [hWne]
      calc Complex.exp (w * (jc : ℂ)) * ((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ) *
              ((g j : ℂ) * ((((j : ℝ) - (jc : ℝ)) / (W : ℝ)) : ℂ) ^ n))
          = (g j : ℂ) * (Complex.exp (w * (jc : ℂ)) *
              (((w * (W : ℂ)) ^ n * ((((j : ℝ) - (jc : ℝ)) / (W : ℝ)) : ℂ) ^ n) / (Nat.factorial n : ℂ))) := by ring
        _ = (g j : ℂ) * (Complex.exp (w * (jc : ℂ)) *
              ((w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n / (Nat.factorial n : ℂ))) := by rw [hdiv]
  rw [happrox] at hmul
  have hdiff : ‖(∑ j ∈ Finset.Ico a b, (g j : ℂ) * Complex.exp (w * (j : ℂ))) -
      (∑ j ∈ Finset.Ico a b, (g j : ℂ) *
        (Complex.exp (w * (jc : ℂ)) * ∑ n ∈ Finset.range Nt, (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n / (Nat.factorial n : ℂ)))‖ ≤
      (err : ℝ) / (iScale : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.Ico a b, _‖
        ≤ ∑ j ∈ Finset.Ico a b, ‖(g j : ℂ) * Complex.exp (w * (jc : ℂ)) *
            (Complex.exp (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) -
              ∑ n ∈ Finset.range Nt, (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) ^ n / (Nat.factorial n : ℂ))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => le_of_eq ?_))
          congr 1
          have hexp : Complex.exp (w * (j : ℂ)) = Complex.exp (w * (jc : ℂ)) * Complex.exp (w * (((j : ℝ) - (jc : ℝ)) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp]; ring
      _ ≤ ∑ j ∈ Finset.Ico a b, |g j| * Real.exp (w.re * (jc : ℝ)) *
            ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hre : (w * (jc : ℂ)).re = w.re * (jc : ℝ) := by simp
          rw [hre]
          have hnorm : ‖w * (((j : ℝ) - (jc : ℝ)) : ℂ)‖ ≤ ‖w‖ * (W : ℝ) := by
            rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hdist j hj) (norm_nonneg w)
          have htay := complex_exp_sub_sum_le hnorm Nt
          exact mul_le_mul_of_nonneg_left htay (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
      _ = Real.exp (w.re * (jc : ℝ)) * (∑ j ∈ Finset.Ico a b, |g j|) *
            ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ (err : ℝ) / (iScale : ℝ) := herr
  exact CBox.mem_widen hmul hdiff

def evalEListMRAux (expRc : CBox) (bReM bReR bImM bImR : List ℤ) (Nt : ℕ) (errInt : ℤ) :
    ℕ → List ℤ → List ℤ → List CBox
  | 0, _, _ => []
  | k + 1, smM, smR =>
      evalBlockFromBasisMR expRc (smM.take Nt) (smR.take Nt) bReM bReR bImM bImR errInt ::
        evalEListMRAux expRc bReM bReR bImM bImR Nt errInt k smM.tail smR.tail

private lemma evalEListMRAux_len (expRc : CBox) (bReM bReR bImM bImR : List ℤ) (Nt : ℕ) (errInt : ℤ)
    (k : ℕ) (smM smR : List ℤ) :
    (evalEListMRAux expRc bReM bReR bImM bImR Nt errInt k smM smR).length = k := by
  induction k generalizing smM smR with
  | zero => rfl
  | succ k ih => simp [evalEListMRAux, ih]

private lemma evalEListMRAux_getD (expRc : CBox) (bReM bReR bImM bImR : List ℤ) (Nt : ℕ) (errInt : ℤ) :
    ∀ (k d : ℕ) (smM smR : List ℤ), d < k →
      (evalEListMRAux expRc bReM bReR bImM bImR Nt errInt k smM smR).getD d (CBox.ofIBox (IBox.ofInt 0)) =
        evalBlockFromBasisMR expRc ((smM.drop d).take Nt) ((smR.drop d).take Nt) bReM bReR bImM bImR errInt
  | 0, _, _, _, hd => by omega
  | k + 1, 0, smM, smR, _ => by simp [evalEListMRAux]
  | k + 1, d + 1, smM, smR, hd => by
      simp only [evalEListMRAux, List.getD_cons_succ]
      rw [evalEListMRAux_getD expRc bReM bReR bImM bImR Nt errInt k d smM.tail smR.tail (by omega)]
      cases smM <;> cases smR <;> simp [List.drop]

def evalRBlockPowListBoxMR (W L Nt m rc : ℕ) (r2 : IBox2) (uRe expRcBa : IBox)
    (smM smR : List ℤ) : List CBox :=
  let cs := IBox2.cosSinOctant2 32768 (m * rc)
  let expRc : CBox := ⟨toIBox2 (r2.mulFast cs.1), toIBox2 (r2.mulFast cs.2.neg)⟩
  let uBox := expArgPosBox jM m W jSigmaNum jSigmaDen
  let basis := evalCBasis uBox Nt
  let bReM := basis.map (fun z : CBox => iboxMid z.re)
  let bReR := basis.map (fun z : CBox => iboxRad z.re)
  let bImM := basis.map (fun z : CBox => iboxMid z.im)
  let bImR := basis.map (fun z : CBox => iboxRad z.im)
  let uIm := IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ))
  let uHi := uRe.add uIm
  let expU := uHi.expHalve 13
  let remBox := (powDivFactBox uHi Nt).mulFast expU
  let errInt := (expRcBa.mulFast remBox).hi
  evalEListMRAux expRc bReM bReR bImM bImR Nt errInt (2 * L - 1) smM smR

private lemma evalRBlockPowListBoxMR_len (W L Nt m rc : ℕ) (r2 : IBox2) (uRe expRcBa : IBox)
    (smM smR : List ℤ) :
    (evalRBlockPowListBoxMR W L Nt m rc r2 uRe expRcBa smM smR).length = 2 * L - 1 :=
  evalEListMRAux_len ..

private lemma mem_evalRBlockPowListBoxMR {a b rc W L Nt P m : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hW_le : W ≤ 1400) (hm : m < 112)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    (hP : 2 * L + Nt ≤ P + 1) :
    let sps := shiftedPowSumsFast a b rc P
    let scaledMoms := (List.range (2 * L + Nt)).map (fun k => IBox.ofRat (sps.getD k 0) ((W : ℤ) ^ k))
    let r2 := expSplit2Fast (7 * (rc : ℤ)) 20000
    let uRe := IBox.ofRat (7 * (W : ℤ)) 20000
    let expRcBa := (toIBox2 r2).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ))
    ∀ d < 2 * L - 1,
      ((evalRBlockPowListBoxMR W L Nt m rc r2 uRe expRcBa
          (scaledMoms.map iboxMid) (scaledMoms.map iboxRad)).getD d (CBox.ofIBox (IBox.ofInt 0))).mem
        (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) := by
  intro sps scaledMoms r2 uRe expRcBa d hd
  set w : ℂ := ((7 / 20000 : ℝ) : ℂ) + (-(2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I
  have hsum_eq : (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) =
      ∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) * Complex.exp (w * (r : ℂ)) :=
    Finset.sum_congr rfl (fun r _ => by rw [exp_pos_conj_root_eq])
  rw [hsum_eq]
  have hr2_eq : r2 = IBox2.expSplit2 (7 * (rc : ℤ)) 20000 := expSplit2Fast_eq _ _
  have hsps_eq : sps = shiftedPowSums a b rc P := shiftedPowSumsFast_eq a b rc P
  have hexp : (⟨toIBox2 (r2.mulFast (IBox2.cosSinOctant2 32768 (m * rc)).1),
      toIBox2 (r2.mulFast (IBox2.cosSinOctant2 32768 (m * rc)).2.neg)⟩ : CBox).mem
      (Complex.exp (w * (rc : ℂ))) := by
    rw [hr2_eq]
    have h := mem_cbExpPosConjRootTight2 m rc
    rw [exp_pos_conj_root_eq jM m rc (7 / 20000 : ℝ)] at h
    unfold cbExpPosConjRootTight2 at h
    exact h
  have hu := mem_expArgPosBox (M := jM) (m := m) (W := W) (by decide)
    (sigmaNum := jSigmaNum) (sigmaDen := jSigmaDen) (by decide)
  have hu_eq : ((((jSigmaNum : ℝ) / (jSigmaDen : ℝ) : ℝ) : ℂ) +
      (-(2 * Real.pi * (m : ℝ) / (jM : ℝ)) : ℝ) * Complex.I) * (W : ℂ) = w * (W : ℂ) := by
    dsimp [w, jSigmaNum, jSigmaDen]; push_cast; rfl
  rw [hu_eq] at hu
  have hbasis := mem_evalCBasis hu Nt
  set basis := evalCBasis (expArgPosBox jM m W jSigmaNum jSigmaDen) Nt
  have hWr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hsm_len : scaledMoms.length = 2 * L + Nt := by simp [scaledMoms]
  have hmoms : ∀ n < Nt,
      |(∑ r ∈ Finset.Ico a b, ((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d) * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ n) -
        ((((scaledMoms.map iboxMid).drop d).take Nt).getD n 0 : ℝ) / (iScale : ℝ)| ≤
      ((((scaledMoms.map iboxRad).drop d).take Nt).getD n 0 : ℝ) / (iScale : ℝ) ∧
      0 ≤ (((scaledMoms.map iboxRad).drop d).take Nt).getD n 0 := by
    intro n hn
    have hdn : d + n < 2 * L + Nt := by omega
    have hlen1 : n < (((scaledMoms.map iboxMid).drop d).take Nt).length := by simp [hsm_len]; omega
    have hlen2 : n < (((scaledMoms.map iboxRad).drop d).take Nt).length := by simp [hsm_len]; omega
    rw [List.getD_eq_getElem _ _ hlen1, List.getD_eq_getElem _ _ hlen2]
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, scaledMoms, List.getElem_range]
    have hpow_pos : (0 : ℤ) < (W : ℤ) ^ (d + n) := pow_pos (Int.natCast_pos.mpr hW) (d + n)
    have hrat := IBox.mem_ofRat (sps.getD (d + n) 0) hpow_pos
    have hval : ((sps.getD (d + n) 0 : ℤ) : ℝ) / (((W : ℤ) ^ (d + n) : ℤ) : ℝ) =
        ∑ r ∈ Finset.Ico a b, ((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d) * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ n := by
      rw [hsps_eq, shiftedPowSums_getD a b rc P hab (by omega), Finset.sum_div]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← pow_add, div_pow]; push_cast; rfl
    rw [hval] at hrat
    exact iboxMid_rad_bounds hrat
  have hbRe : ∀ n < Nt,
      |(((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)).re) - ((basis.map (fun z : CBox => iboxMid z.re)).getD n 0 : ℝ) / (iScale : ℝ)| ≤
      ((basis.map (fun z : CBox => iboxRad z.re)).getD n 0 : ℝ) / (iScale : ℝ) ∧
      0 ≤ (basis.map (fun z : CBox => iboxRad z.re)).getD n 0 := by
    intro n hn
    have hb_n := hbasis.2 n hn
    rw [List.getD_eq_getElem _ _ (by simp [hbasis.1, hn]),
        List.getD_eq_getElem _ _ (by simp [hbasis.1, hn]),
        List.getElem_map, List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by rw [hbasis.1]; exact hn)] at hb_n
    exact iboxMid_rad_bounds hb_n.1
  have hbIm : ∀ n < Nt,
      |(((w * (W : ℂ)) ^ n / (Nat.factorial n : ℂ)).im) - ((basis.map (fun z : CBox => iboxMid z.im)).getD n 0 : ℝ) / (iScale : ℝ)| ≤
      ((basis.map (fun z : CBox => iboxRad z.im)).getD n 0 : ℝ) / (iScale : ℝ) ∧
      0 ≤ (basis.map (fun z : CBox => iboxRad z.im)).getD n 0 := by
    intro n hn
    have hb_n := hbasis.2 n hn
    rw [List.getD_eq_getElem _ _ (by simp [hbasis.1, hn]),
        List.getD_eq_getElem _ _ (by simp [hbasis.1, hn]),
        List.getElem_map, List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by rw [hbasis.1]; exact hn)] at hb_n
    exact iboxMid_rad_bounds hb_n.2
  set uReR : ℝ := (7 * (W : ℝ)) / 20000
  set uImR : ℝ := Real.pi * ((2 * (W : ℝ) * (m : ℝ)) / (jM : ℝ))
  have hw_le : ‖w‖ * (W : ℝ) ≤ uReR + uImR := by
    have hnorm : ‖w‖ ≤ |w.re| + |w.im| := by
      have h1 := norm_add_le (w.re : ℂ) ((w.im : ℂ) * Complex.I)
      have h2 : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
      rw [h2, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs] at h1
      exact h1
    have hwre : |w.re| = 7 / 20000 := by
      have : w.re = 7 / 20000 := by simp [w]
      rw [this]; norm_num
    have hwim : |w.im| = 2 * Real.pi * (m : ℝ) / (jM : ℝ) := by
      have : w.im = -(2 * Real.pi * (m : ℝ) / (jM : ℝ)) := by simp [w]
      rw [this, abs_neg, abs_of_nonneg (by unfold jM; positivity)]
    have h3 : (|w.re| + |w.im|) * (W : ℝ) = uReR + uImR := by rw [hwre, hwim]; dsimp [uReR, uImR]; ring
    nlinarith [hnorm, hWr]
  have huHi_m : (uRe.add (IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ)))).mem (uReR + uImR) := by
    refine IBox.mem_add ?_ (IBox.mem_mulFast IBox.mem_pi ?_)
    · have h1 := IBox.mem_ofRat (7 * (W : ℤ)) (by decide : (0 : ℤ) < 20000)
      convert h1 using 1; dsimp [uReR]; push_cast; ring
    · have h1 := IBox.mem_ofRat (2 * (W : ℤ) * (m : ℤ)) (by decide : (0 : ℤ) < (jM : ℤ))
      convert h1 using 1; push_cast; ring
  have huHi_small : |(uReR + uImR) / ((2 ^ 13 : ℕ) : ℝ)| ≤ 1 / 1000 := by
    rw [abs_of_nonneg (by dsimp [uReR, uImR, jM]; positivity)]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hW_r : (W : ℝ) ≤ 1400 := by exact_mod_cast hW_le
    have hm_r : (m : ℝ) ≤ 112 := by exact_mod_cast (le_of_lt hm)
    have hprod : (W : ℝ) * (m : ℝ) ≤ 1400 * 112 :=
      mul_le_mul hW_r hm_r (Nat.cast_nonneg m) (by norm_num)
    dsimp [uReR, uImR, jM]
    have h1 : Real.pi * (2 * (W : ℝ) * (m : ℝ) / 262144) ≤ 4 * (2 * (1400 * 112) / 262144) := by
      have hwm_nn : 0 ≤ 2 * (W : ℝ) * (m : ℝ) / 262144 := by positivity
      have hwm_le : 2 * (W : ℝ) * (m : ℝ) / 262144 ≤ 2 * (1400 * 112) / 262144 := by linarith only [hprod]
      exact mul_le_mul hpi.le hwm_le hwm_nn (by norm_num)
    norm_num at h1 ⊢
    linarith only [hW_r, h1]
  have hexpRc_m : (toIBox2 r2).mem (Real.exp (w.re * (rc : ℝ))) := by
    rw [hr2_eq]
    have h := mem_toIBox2 (IBox2.mem_expSplit2 (7 * (rc : ℤ)) (by decide : (0 : ℤ) < 20000))
    convert h using 1; dsimp [w]; simp; ring
  have hba_m : (IBox.ofInt ((b - a : ℕ) : ℤ)).mem ((b - a : ℕ) : ℝ) := by
    simpa using IBox.mem_ofInt ((b - a : ℕ) : ℤ)
  have hrem_m := IBox.mem_mulFast (mem_powDivFactBox huHi_m Nt) (IBox.mem_expHalve 13 huHi_m huHi_small)
  have hprod_m := IBox.mem_mulFast (IBox.mem_mulFast hexpRc_m hba_m) hrem_m
  have hsum_abs : ∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d| ≤ ((b - a : ℕ) : ℝ) := by
    calc ∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d|
        ≤ ∑ _r ∈ Finset.Ico a b, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (by rw [abs_div, abs_of_pos hWr, div_le_one hWr]; exact hdist r hr)
      _ = ((b - a : ℕ) : ℝ) := by simp
  have hmono_rem : (‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ)) ≤
      (uReR + uImR) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (uReR + uImR) :=
    mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw_le Nt) (by positivity))
      (Real.exp_le_exp.mpr hw_le) (Real.exp_nonneg _) (by positivity)
  have herr : Real.exp (w.re * (rc : ℝ)) *
      (∑ r ∈ Finset.Ico a b, |(((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d|) *
      ((‖w‖ * (W : ℝ)) ^ Nt / (Nat.factorial Nt : ℝ) * Real.exp (‖w‖ * (W : ℝ))) ≤
      ((expRcBa.mulFast ((powDivFactBox (uRe.add (IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ)))) Nt).mulFast
        ((uRe.add (IBox.pi.mulFast (IBox.ofRat (2 * (W : ℤ) * (m : ℤ)) (jM : ℤ)))).expHalve 13))).hi : ℝ) / (iScale : ℝ) := by
    have hstep := mul_le_mul
      (mul_le_mul_of_nonneg_left hsum_abs (Real.exp_nonneg (w.re * (rc : ℝ))))
      hmono_rem (by positivity) (mul_nonneg (Real.exp_nonneg (w.re * (rc : ℝ))) (Nat.cast_nonneg _))
    exact hstep.trans hprod_m.2
  unfold evalRBlockPowListBoxMR
  dsimp only
  rw [evalEListMRAux_getD _ _ _ _ _ _ _ (2 * L - 1) d _ _ hd]
  exact mem_evalBlockFromBasisMR hW hdist hexp
    (by simp [hsm_len]; omega) (by simp [hsm_len]; omega)
    (by simp [hbasis.1]) (by simp [hbasis.1]) (by simp [hbasis.1]) (by simp [hbasis.1])
    hmoms hbRe hbIm herr

/-! ### Polynomial Convolution & 66 Upper-Triangle Pair Folding -/

def upperPairs11 : List (Fin 11 × Fin 11) := upperPairs11Psi

private lemma sum_fin11_upperPairs11_complex (F G : Fin 11 → Fin 11 → ℂ)
    (hF : ∀ s₁ s₂, F s₂ s₁ = F s₁ s₂) :
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, F s₁ s₂ * G s₁ s₂ =
      (upperPairs11.map (fun pr => F pr.1 pr.2 * (if pr.1 = pr.2 then G pr.1 pr.2 else G pr.1 pr.2 + G pr.2 pr.1))).sum := by
  have hsplit : ∀ (s₁ : Fin 11),
      ∑ s₂ : Fin 11, F s₁ s₂ * G s₁ s₂ =
        (∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin 11 => s₁.1 ≤ s₂.1), F s₁ s₂ * G s₁ s₂) +
        (∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin 11 => ¬ s₁.1 ≤ s₂.1), F s₁ s₂ * G s₁ s₂) :=
    fun s₁ => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have htot : ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, F s₁ s₂ * G s₁ s₂ =
      (∑ s₁ : Fin 11, ∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin 11 => s₁.1 ≤ s₂.1), F s₁ s₂ * G s₁ s₂) +
      (∑ s₁ : Fin 11, ∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin 11 => ¬ s₁.1 ≤ s₂.1), F s₁ s₂ * G s₁ s₂) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun s₁ _ => hsplit s₁)
  have hlower : (∑ s₁ : Fin 11, ∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin 11 => ¬ s₁.1 ≤ s₂.1), F s₁ s₂ * G s₁ s₂) =
      ∑ s₁ : Fin 11, ∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin 11 => s₁.1 ≤ s₂.1),
        if s₁ = s₂ then (0 : ℂ) else F s₁ s₂ * G s₂ s₁ := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
    by_cases hlt : s₁.1 < s₂.1
    · have h1 : ¬ s₂.1 ≤ s₁.1 := by omega
      have h2 : s₁.1 ≤ s₂.1 := by omega
      have hne : s₁ ≠ s₂ := fun he => by subst he; omega
      simp [h1, h2, hne, hF s₁ s₂]
    · by_cases heq : s₁ = s₂
      · subst heq; simp
      · have h1 : s₂.1 ≤ s₁.1 := by omega
        have h2 : ¬ s₁.1 ≤ s₂.1 := by intro hle; exact heq (Fin.ext (by omega))
        simp [h1, h2]
  rw [htot, hlower, ← Finset.sum_add_distrib]
  have hcomb : ∑ s₁ : Fin 11,
      ((∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin 11 => s₁.1 ≤ s₂.1), F s₁ s₂ * G s₁ s₂) +
       (∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin 11 => s₁.1 ≤ s₂.1), if s₁ = s₂ then 0 else F s₁ s₂ * G s₂ s₁)) =
      ∑ s₁ : Fin 11, ∑ s₂ ∈ Finset.univ.filter (fun s₂ : Fin 11 => s₁.1 ≤ s₂.1),
        F s₁ s₂ * (if s₁ = s₂ then G s₁ s₂ else G s₁ s₂ + G s₂ s₁) := by
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    split_ifs <;> ring
  rw [hcomb]
  unfold upperPairs11 upperPairs11Psi
  have hflat : ∀ (l : List (Fin 11)) (f : Fin 11 → List ℂ),
      (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
    intro l f; induction l with | nil => simp | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]
  rw [List.map_flatMap, hflat]
  rw [← sum_finRange_11_complex]
  refine congrArg List.sum (List.map_congr_left fun s₁ _ => ?_)
  rw [List.map_map]
  have hnd : ((List.finRange 11).filter (fun s₂ => decide (s₁.1 ≤ s₂.1))).Nodup :=
    (List.nodup_finRange 11).filter _
  have htoFinset : ((List.finRange 11).filter (fun s₂ => decide (s₁.1 ≤ s₂.1))).toFinset =
      Finset.univ.filter (fun s₂ : Fin 11 => s₁.1 ≤ s₂.1) := by
    ext x; simp
  rw [← htoFinset, List.sum_toFinset _ hnd]
  rfl

private lemma sum_fin11_upperPairs11_real (E G : Fin 11 → Fin 11 → ℝ)
    (hE : ∀ s₁ s₂, E s₂ s₁ = E s₁ s₂) :
    ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, E s₁ s₂ * G s₁ s₂ =
      (upperPairs11.map (fun pr => E pr.1 pr.2 * (if pr.1 = pr.2 then G pr.1 pr.2 else G pr.1 pr.2 + G pr.2 pr.1))).sum := by
  have hc := sum_fin11_upperPairs11_complex (fun s₁ s₂ => (E s₁ s₂ : ℂ)) (fun s₁ s₂ => (G s₁ s₂ : ℂ))
    (fun s₁ s₂ => by exact_mod_cast hE s₁ s₂)
  have hre := congrArg Complex.re hc
  have hlhs : (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, (E s₁ s₂ : ℂ) * (G s₁ s₂ : ℂ)).re =
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, E s₁ s₂ * G s₁ s₂ := by
    simp [Complex.re_sum]
  have hrhs : ((upperPairs11.map (fun pr => (E pr.1 pr.2 : ℂ) *
      (if pr.1 = pr.2 then (G pr.1 pr.2 : ℂ) else (G pr.1 pr.2 : ℂ) + (G pr.2 pr.1 : ℂ)))).sum).re =
      (upperPairs11.map (fun pr => E pr.1 pr.2 *
        (if pr.1 = pr.2 then G pr.1 pr.2 else G pr.1 pr.2 + G pr.2 pr.1))).sum := by
    have hre_list : ∀ (l : List ℂ), l.sum.re = (l.map Complex.re).sum := by
      intro l; induction l with | nil => simp | cons x xs ih => simp [ih]
    rw [hre_list, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun pr _ => ?_)
    dsimp only [Function.comp_def]
    split_ifs <;> simp
  linarith

def polyConvIBox (p q : List IBox) (L : ℕ) : List IBox :=
  (List.range (2 * L - 1)).map (fun d =>
    (List.range L).foldl (fun acc k₁ =>
      if k₁ ≤ d ∧ d - k₁ < L then
        acc.add ((p.getD k₁ (IBox.ofInt 0)).mulFast (q.getD (d - k₁) (IBox.ofInt 0)))
      else acc) (IBox.ofInt 0))

private lemma polyConvIBox_len (p q : List IBox) (L : ℕ) :
    (polyConvIBox p q L).length = 2 * L - 1 := by
  simp [polyConvIBox]

private lemma evalPoly_eq_sum_range (p : List ℝ) (u : ℝ) :
    evalPoly p u = ∑ k ∈ Finset.range p.length, p.getD k 0 * u ^ k := by
  induction p with
  | nil => simp [evalPoly]
  | cons c cs ih =>
      simp only [evalPoly, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
        List.getD_cons_succ, pow_zero, mul_one, ih, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']; ring

private lemma evalPoly_mul_eq_sum_conv (p q : List ℝ) (L : ℕ)
    (hp : p.length = L) (hq : q.length = L) (hL : 1 ≤ L) (u : ℝ) :
    evalPoly p u * evalPoly q u =
      ∑ d ∈ Finset.range (2 * L - 1),
        (∑ k₁ ∈ Finset.range L, if k₁ ≤ d ∧ d - k₁ < L then p.getD k₁ 0 * q.getD (d - k₁) 0 else 0) * u ^ d := by
  rw [evalPoly_eq_sum_range, evalPoly_eq_sum_range, hp, hq]
  rw [Finset.sum_mul]
  trans ∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L, p.getD k₁ 0 * q.getD k₂ 0 * u ^ (k₁ + k₂)
  · refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [pow_add]; ring
  · have hswap : ∑ d ∈ Finset.range (2 * L - 1),
        (∑ k₁ ∈ Finset.range L, if k₁ ≤ d ∧ d - k₁ < L then p.getD k₁ 0 * q.getD (d - k₁) 0 else 0) * u ^ d =
        ∑ k₁ ∈ Finset.range L, ∑ d ∈ Finset.range (2 * L - 1),
          if k₁ ≤ d ∧ d - k₁ < L then p.getD k₁ 0 * q.getD (d - k₁) 0 * u ^ d else 0 := by
      trans ∑ d ∈ Finset.range (2 * L - 1), ∑ k₁ ∈ Finset.range L,
          if k₁ ≤ d ∧ d - k₁ < L then p.getD k₁ 0 * q.getD (d - k₁) 0 * u ^ d else 0
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        split_ifs <;> ring
      · exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have hk1 : k₁ < L := Finset.mem_range.mp hk₁
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k₂ _ => k₁ + k₂) ?_ ?_ ?_ ?_
    · intro k₂ hk₂
      simp only [Finset.mem_filter, Finset.mem_range] at hk₂ ⊢
      omega
    · intro a₁ _ a₂ _ heq
      omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd
      refine ⟨d - k₁, Finset.mem_range.mpr hd.2.2, by omega⟩
    · intro k₂ _
      have hsub : k₁ + k₂ - k₁ = k₂ := by omega
      rw [hsub]

private lemma mem_polyConvIBox {pBox qBox : List IBox} {p q : List ℝ} {L : ℕ}
    (hpL : pBox.length = L) (hqL : qBox.length = L)
    (hp : PolyMem pBox p) (hq : PolyMem qBox q) (d : ℕ) (hd : d < 2 * L - 1) :
    ((polyConvIBox pBox qBox L).getD d (IBox.ofInt 0)).mem
      (∑ k₁ ∈ Finset.range L, if k₁ ≤ d ∧ d - k₁ < L then p.getD k₁ 0 * q.getD (d - k₁) 0 else 0) := by
  have hp_mem : ∀ k < L, (pBox.getD k (IBox.ofInt 0)).mem (p.getD k 0) := by
    intro k hk
    have h1 : k < pBox.length := by omega
    have h2 : k < p.length := by rw [← hp.length_eq]; exact h1
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
    exact mr_polyMem_getElem hp k h1
  have hq_mem : ∀ k < L, (qBox.getD k (IBox.ofInt 0)).mem (q.getD k 0) := by
    intro k hk
    have h1 : k < qBox.length := by omega
    have h2 : k < q.length := by rw [← hq.length_eq]; exact h1
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
    exact mr_polyMem_getElem hq k h1
  unfold polyConvIBox
  rw [List.getD_eq_getElem _ _ (by simp [hd]), List.getElem_map, List.getElem_range]
  have hfold : ∀ (ks : List ℕ) (init : IBox) (x0 : ℝ), init.mem x0 →
      (∀ k ∈ ks, k < L) →
      (ks.foldl (fun acc k₁ =>
        if k₁ ≤ d ∧ d - k₁ < L then
          acc.add ((pBox.getD k₁ (IBox.ofInt 0)).mulFast (qBox.getD (d - k₁) (IBox.ofInt 0)))
        else acc) init).mem
      (x0 + (ks.map (fun k₁ => if k₁ ≤ d ∧ d - k₁ < L then p.getD k₁ 0 * q.getD (d - k₁) 0 else 0)).sum) := by
    intro ks
    induction ks with
    | nil => intro init x0 h0 _; simpa using h0
    | cons k kt ih =>
        intro init x0 h0 hks
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        by_cases hc : k ≤ d ∧ d - k < L
        · simp only [if_pos hc]
          have hstep := IBox.mem_add h0 (IBox.mem_mulFast (hp_mem k (hks k (List.mem_cons_self ..))) (hq_mem (d - k) hc.2))
          have hrec := ih _ _ hstep (fun y hy => hks y (List.mem_cons_of_mem _ hy))
          rwa [add_assoc] at hrec
        · simp only [if_neg hc]
          have hrec := ih init x0 h0 (fun y hy => hks y (List.mem_cons_of_mem _ hy))
          simpa using hrec
  have h0 := hfold (List.range L) (IBox.ofInt 0) 0 (by simpa using IBox.mem_ofInt 0) (fun k hk => List.mem_range.mp hk)
  rw [zero_add] at h0
  have hsum_eq : ((List.range L).map (fun k₁ => if k₁ ≤ d ∧ d - k₁ < L then p.getD k₁ 0 * q.getD (d - k₁) 0 else 0)).sum =
      ∑ k₁ ∈ Finset.range L, if k₁ ≤ d ∧ d - k₁ < L then p.getD k₁ 0 * q.getD (d - k₁) 0 else 0 := by
    have h := mr_sum_range_list_real (fun k₁ => if k₁ ≤ d ∧ d - k₁ < L then p.getD k₁ 0 * q.getD (d - k₁) 0 else 0) L
    exact h
  rwa [hsum_eq] at h0

structure PairConvPre where
  cM : List ℤ
  cR : List ℤ
  sumCR : ℤ
  sumCM : ℤ
  e12 : ℤ

structure PsiPairPre where
  reM : ℤ
  reR : ℤ
  imM : ℤ
  imR : ℤ
  absHi : ℤ

def mkPsiPairs66 (psiMat : List (List CBox)) : List PsiPairPre :=
  let psiGet := psiMatLookup psiMat
  upperPairs11.map (fun pr =>
    let p12 := psiGet pr.1 pr.2
    let p := if pr.1 == pr.2 then p12 else p12.add (psiGet pr.2 pr.1)
    let aHi := if pr.1 == pr.2 then p12.normL1Hi else p12.normL1Hi + (psiGet pr.2 pr.1).normL1Hi
    { reM := iboxMid p.re, reR := iboxRad p.re,
      imM := iboxMid p.im, imR := iboxRad p.im, absHi := aHi })

private def cboxAddScaleNat (acc : CBox) (c : ℕ) (z : CBox) : CBox :=
  ⟨⟨acc.re.lo + (c : ℤ) * z.re.lo, acc.re.hi + (c : ℤ) * z.re.hi⟩,
   ⟨acc.im.lo + (c : ℤ) * z.im.lo, acc.im.hi + (c : ℤ) * z.im.hi⟩⟩

private lemma cboxAddScaleNat_mem {acc z : CBox} {a w : ℂ} (c : ℕ)
    (ha : acc.mem a) (hz : z.mem w) :
    (cboxAddScaleNat acc c z).mem (a + (c : ℂ) * w) := by
  have hS : (0 : ℝ) < (iScale : ℝ) := iScale_pos
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  rcases ha with ⟨⟨hre_lo, hre_hi⟩, ⟨him_lo, him_hi⟩⟩
  rcases hz with ⟨⟨zre_lo, zre_hi⟩, ⟨zim_lo, zim_hi⟩⟩
  constructor <;> constructor <;>
    simp only [cboxAddScaleNat, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, add_div, mul_div_assoc]
  · exact add_le_add hre_lo (mul_le_mul_of_nonneg_left zre_lo hc)
  · exact add_le_add hre_hi (mul_le_mul_of_nonneg_left zre_hi hc)
  · exact add_le_add him_lo (mul_le_mul_of_nonneg_left zim_lo hc)
  · exact add_le_add him_hi (mul_le_mul_of_nonneg_left zim_hi hc)

private def evalPsiProds77Aux (Q : List CBox) :
    List (ℕ × ℕ × ℕ) → List CBox → List CBox
  | [], acc => acc
  | (p, e, _) :: rest, acc =>
      let zeroC := CBox.ofIBox (IBox.ofInt 0)
      let v := if p == 0 then Q.getD e zeroC else (acc.getD p zeroC).mulFast (Q.getD e zeroC)
      evalPsiProds77Aux Q rest (acc ++ [v])

def evalPsiMonoms77 (Q : List CBox) : List CBox :=
  let zeroC := CBox.ofIBox (IBox.ofInt 0)
  let oneC := CBox.ofIBox (IBox.ofInt 1)
  let p0 := Q.getD 0 zeroC
  let p0_33 := cboxPowCentered33Fast p0
  let p0_34 := p0_33.mulFast p0
  let p0_35 := p0_34.mulFast p0
  let p0_36 := p0_35.mulFast p0
  let p0_37 := p0_36.mulFast p0
  let p0_38 := p0_37.mulFast p0
  let p0_39 := p0_38.mulFast p0
  let p0Pow33 : ℕ → CBox
    | 0 => p0_33 | 1 => p0_34 | 2 => p0_35 | 3 => p0_36 | 4 => p0_37 | 5 => p0_38 | _ => p0_39
  let prods := evalPsiProds77Aux Q psiMonomEdges [oneC]
  p0_39 :: (List.zipWith (fun pr ed => pr.mulFast (p0Pow33 (6 - ed.2.2))) prods.tail psiMonomEdges)

private def evalPsiPairs66Core (mVals : List CBox) : List PsiPairPre :=
  let zeroC := CBox.ofIBox (IBox.ofInt 0)
  List.zipWith (fun idx row =>
    let acc := row.foldl (fun a p => cboxAddScaleNat a p.1 (mVals.getD p.2 zeroC)) zeroC
    let p12 := acc.divNat (10 ^ (trialAngularDeg idx.1 + trialAngularDeg idx.2))
    let p := if idx.1 == idx.2 then p12 else p12.add p12
    let aHi := if idx.1 == idx.2 then p12.normL1Hi else p12.normL1Hi + p12.normL1Hi
    { reM := iboxMid p.re, reR := iboxRad p.re,
      imM := iboxMid p.im, imR := iboxRad p.im, absHi := aHi })
    upperPairs11Psi psiUpper66Table

def evalPsiPairs66Fast (Q : List CBox) : List PsiPairPre :=
  evalPsiPairs66Core (evalPsiMonoms77 Q)

private lemma upperPairs11_eq_psi : upperPairs11 = upperPairs11Psi := rfl

private lemma evalPsiPairs66Core_len (mVals : List CBox) :
    (evalPsiPairs66Core mVals).length = upperPairs11.length := by
  unfold evalPsiPairs66Core
  rw [List.length_zipWith, upperPairs11_eq_psi, upperPairs11Psi_len, psiUpper66Table_len]
  simp

lemma evalPsiPairs66Fast_len (Q : List CBox) :
    (evalPsiPairs66Fast Q).length = upperPairs11.length :=
  evalPsiPairs66Core_len (evalPsiMonoms77 Q)

private lemma evalPsiProds77Aux_len (Q : List CBox) :
    ∀ (eds : List (ℕ × ℕ × ℕ)) (acc : List CBox),
      (evalPsiProds77Aux Q eds acc).length = acc.length + eds.length
  | [], acc => by simp [evalPsiProds77Aux]
  | (p, e, l) :: rest, acc => by
      simp only [evalPsiProds77Aux]
      rw [evalPsiProds77Aux_len Q rest (acc ++ [_]), List.length_append, List.length_singleton, List.length_cons]
      omega

private lemma evalPsiProds77Aux_mem {N_tr : ℕ} {f : ℕ → ℝ} {z : ℂ} {Q : List CBox}
    (hQ : ∀ e < 13, (Q.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr f e z)) :
    ∀ (n : ℕ) (eds : List (ℕ × ℕ × ℕ)) (acc : List CBox),
      acc.length = n + 1 →
      eds = psiMonomEdges.drop n →
      (∀ i ≤ n, (acc.getD i (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ (psiMonomExps.getD i []).sum : ℂ) *
          ((psiMonomExps.getD i []).map (fun e => shellGenPolyN N_tr f e z)).prod)) →
      ∀ i < 77, ((evalPsiProds77Aux Q eds acc).getD i (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ (psiMonomExps.getD i []).sum : ℂ) *
          ((psiMonomExps.getD i []).map (fun e => shellGenPolyN N_tr f e z)).prod)
  | n, [], acc, hlen, heds, hacc => by
      have hge : 76 ≤ n := by
        have h1 : (psiMonomEdges.drop n).length = 0 := by rw [← heds]; rfl
        rw [List.length_drop, psiMonomEdges_len] at h1; omega
      intro i hi
      simp only [evalPsiProds77Aux]
      exact hacc i (by omega)
  | n, (p, e, l) :: rest, acc, hlen, heds, hacc => by
      have hn : n < 76 := by
        by_contra h
        have h1 : psiMonomEdges.drop n = [] := List.drop_eq_nil_of_le (by rw [psiMonomEdges_len]; omega)
        rw [h1] at heds; cases heds
      have hed_eq : psiMonomEdges.getD n (0, 0, 0) = (p, e, l) := by
        rw [List.getD_eq_getElem _ _ (by rw [psiMonomEdges_len]; exact hn)]
        have h2 : psiMonomEdges.drop n = psiMonomEdges[n]'(by rw [psiMonomEdges_len]; exact hn) :: psiMonomEdges.drop (n + 1) :=
          List.drop_eq_getElem_cons (by rw [psiMonomEdges_len]; exact hn)
        rw [h2] at heds; exact (List.cons.inj heds).1.symm
      have hrest : rest = psiMonomEdges.drop (n + 1) := by
        have h2 : psiMonomEdges.drop n = psiMonomEdges[n]'(by rw [psiMonomEdges_len]; exact hn) :: psiMonomEdges.drop (n + 1) :=
          List.drop_eq_getElem_cons (by rw [psiMonomEdges_len]; exact hn)
        rw [h2] at heds; exact (List.cons.inj heds).2
      have hval := psiMonomEdges_valid n hn
      rw [hed_eq] at hval
      rcases hval with ⟨hp_lt, he_lt, _, hexp_eq, _⟩
      set zeroC := CBox.ofIBox (IBox.ofInt 0)
      set v := if p == 0 then Q.getD e zeroC else (acc.getD p zeroC).mulFast (Q.getD e zeroC)
      have hv_mem : v.mem (((10 : ℝ) ^ (psiMonomExps.getD (n + 1) []).sum : ℂ) *
          ((psiMonomExps.getD (n + 1) []).map (fun e => shellGenPolyN N_tr f e z)).prod) := by
        rw [hexp_eq, List.sum_append, List.sum_singleton, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
        by_cases hp0 : p = 0
        · subst hp0
          dsimp [v]; rw [psiMonomExps_zero]
          simpa using hQ e he_lt
        · have hbp : (p == 0) = false := beq_false_of_ne hp0
          dsimp [v]; rw [hbp, if_neg (by decide)]
          have hmul := CBox.mem_mulFast (hacc p (by omega)) (hQ e he_lt)
          convert hmul using 1
          push_cast; rw [pow_add]; ring
      simp only [evalPsiProds77Aux]
      refine evalPsiProds77Aux_mem hQ (n + 1) rest (acc ++ [v])
        (by rw [List.length_append, List.length_singleton, hlen]) hrest ?_
      intro i hi
      by_cases hil : i ≤ n
      · have h1 : i < acc.length := by omega
        have h1' : i < (acc ++ [v]).length := by rw [List.length_append]; omega
        rw [List.getD_eq_getElem (acc ++ [v]) _ h1', List.getElem_append_left h1]
        have h2 := hacc i hil
        rwa [List.getD_eq_getElem acc _ h1] at h2
      · have hieq : i = n + 1 := by omega
        subst hieq
        have h1' : n + 1 < (acc ++ [v]).length := by rw [List.length_append, List.length_singleton, hlen]; omega
        rw [List.getD_eq_getElem (acc ++ [v]) _ h1', List.getElem_append_right (by omega)]
        simp only [hlen, Nat.sub_self, List.getElem_singleton]
        exact hv_mem

private lemma mem_evalPsiMonoms77 {N_tr : ℕ} {f : ℕ → ℝ} {z : ℂ} {Q : List CBox}
    (hQ : ∀ e < 13, (Q.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr f e z))
    (i : ℕ) (hi : i < 77) :
    ((evalPsiMonoms77 Q).getD i (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ (psiMonomExps.getD i []).sum : ℂ) *
        blockGenPoly39 N_tr f (psiMonomExps.getD i []) z) := by
  set zeroC := CBox.ofIBox (IBox.ofInt 0)
  set oneC := CBox.ofIBox (IBox.ofInt 1)
  set p0 := Q.getD 0 zeroC
  set v0 : ℂ := shellGenPolyN N_tr f 0 z
  have hp0 : p0.mem v0 := by simpa [p0, v0] using hQ 0 (by decide)
  have hp0_33 : (cboxPowCentered33Fast p0).mem (v0 ^ 33) := by
    rw [cboxPowCentered33Fast_eq]; exact mem_cboxPowCentered hp0 33
  set p0_33 := cboxPowCentered33Fast p0
  set p0_34 := p0_33.mulFast p0
  set p0_35 := p0_34.mulFast p0
  set p0_36 := p0_35.mulFast p0
  set p0_37 := p0_36.mulFast p0
  set p0_38 := p0_37.mulFast p0
  set p0_39 := p0_38.mulFast p0
  let p0Pow33 : ℕ → CBox
    | 0 => p0_33 | 1 => p0_34 | 2 => p0_35 | 3 => p0_36 | 4 => p0_37 | 5 => p0_38 | _ => p0_39
  have hp34 : p0_34.mem (v0 ^ 34) := by simpa [pow_succ] using CBox.mem_mulFast hp0_33 hp0
  have hp35 : p0_35.mem (v0 ^ 35) := by simpa [pow_succ] using CBox.mem_mulFast hp34 hp0
  have hp36 : p0_36.mem (v0 ^ 36) := by simpa [pow_succ] using CBox.mem_mulFast hp35 hp0
  have hp37 : p0_37.mem (v0 ^ 37) := by simpa [pow_succ] using CBox.mem_mulFast hp36 hp0
  have hp38 : p0_38.mem (v0 ^ 38) := by simpa [pow_succ] using CBox.mem_mulFast hp37 hp0
  have hp39 : p0_39.mem (v0 ^ 39) := by simpa [pow_succ] using CBox.mem_mulFast hp38 hp0
  have hpPow : ∀ k ≤ 6, (p0Pow33 k).mem (v0 ^ (33 + k)) := by
    intro k hk; interval_cases k
    · exact hp0_33
    · exact hp34
    · exact hp35
    · exact hp36
    · exact hp37
    · exact hp38
    · exact hp39
  set prods := evalPsiProds77Aux Q psiMonomEdges [oneC]
  have hprods := evalPsiProds77Aux_mem hQ 0 psiMonomEdges [oneC] rfl rfl (fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0; rw [psiMonomExps_zero]
    simpa [oneC] using CBox.mem_ofIBox (IBox.mem_ofInt 1))
  have hprods_len : prods.length = 77 := by
    dsimp [prods]; rw [evalPsiProds77Aux_len, psiMonomEdges_len]; rfl
  have hmon_def : evalPsiMonoms77 Q =
      p0_39 :: List.zipWith (fun pr ed => pr.mulFast (p0Pow33 (6 - ed.2.2))) prods.tail psiMonomEdges := rfl
  rw [hmon_def]
  cases i with
  | zero =>
      rw [List.getD_cons_zero, psiMonomExps_zero]
      simpa [blockGenPoly39, v0] using hp39
  | succ k =>
      have hk : k < 76 := by omega
      have hval := psiMonomEdges_valid k hk
      rcases hval with ⟨_, _, hlen_le, _, hlen_eq⟩
      rw [List.getD_cons_succ]
      have hlen_tail : prods.tail.length = 76 := by
        rw [List.length_tail, hprods_len]
      have hlen_zip : (List.zipWith (fun pr ed => pr.mulFast (p0Pow33 (6 - ed.2.2))) prods.tail psiMonomEdges).length = 76 := by
        rw [List.length_zipWith, hlen_tail, psiMonomEdges_len]; rfl
      rw [List.getD_eq_getElem (List.zipWith (fun pr ed => pr.mulFast (p0Pow33 (6 - ed.2.2))) prods.tail psiMonomEdges) _
          (by rw [hlen_zip]; exact hk), List.getElem_zipWith]
      have hpr_eq : prods.tail[k]'(by rw [hlen_tail]; exact hk) = prods.getD (k + 1) zeroC := by
        rw [List.getElem_tail, List.getD_eq_getElem prods _ (by rw [hprods_len]; omega)]
      have hed_eq : psiMonomEdges[k]'(by rw [psiMonomEdges_len]; exact hk) = psiMonomEdges.getD k (0, 0, 0) := by
        rw [List.getD_eq_getElem psiMonomEdges _ (by rw [psiMonomEdges_len]; exact hk)]
      rw [hpr_eq, hed_eq]
      have hmul := CBox.mem_mulFast (hprods (k + 1) (by omega)) (hpPow (6 - (psiMonomEdges.getD k (0, 0, 0)).2.2) (by omega))
      have hrhs : (((10 : ℝ) ^ (psiMonomExps.getD (k + 1) []).sum : ℂ) *
            ((psiMonomExps.getD (k + 1) []).map (fun e => shellGenPolyN N_tr f e z)).prod) *
            v0 ^ (33 + (6 - (psiMonomEdges.getD k (0, 0, 0)).2.2)) =
          ((10 : ℝ) ^ (psiMonomExps.getD (k + 1) []).sum : ℂ) *
            blockGenPoly39 N_tr f (psiMonomExps.getD (k + 1) []) z := by
        unfold blockGenPoly39
        have hexp : 39 - (psiMonomExps.getD (k + 1) []).length = 33 + (6 - (psiMonomEdges.getD k (0, 0, 0)).2.2) := by omega
        rw [hexp]; dsimp [v0]; ring
      rwa [hrhs] at hmul

set_option profiler true in
set_option diagnostics true in
private lemma mem_evalPsiPairs66Row {N_tr : ℕ} {f : ℕ → ℝ} {z : ℂ} (mVals : List CBox)
    (hmVals : ∀ i < 77, (mVals.getD i (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ (psiMonomExps.getD i []).sum : ℂ) *
        blockGenPoly39 N_tr f (psiMonomExps.getD i []) z))
    {PsiVal : Fin 11 → Fin 11 → ℂ}
    (hPsiVal : ∀ s₁ s₂, PsiVal s₁ s₂ =
      ((pairTuples39 s₁ s₂).map (fun q => (q.1 : ℂ) * blockGenPoly39 N_tr f q.2 z)).sum)
    (idx : Fin 11 × Fin 11) (row : List (ℕ × ℕ))
    (hrow_ok : ∀ p ∈ row, p.2 < 77 ∧
      (psiMonomExps.getD p.2 []).sum = trialAngularDeg idx.1 + trialAngularDeg idx.2 ∧
      (psiMonomExps.getD p.2 []).length ≤ 6)
    (hperm1 : (pairTuples39 idx.1 idx.2).Perm (row.map (fun p => (p.1, psiMonomExps.getD p.2 []))))
    (hperm2 : (pairTuples39 idx.2 idx.1).Perm (pairTuples39 idx.1 idx.2)) :
    let zeroC := CBox.ofIBox (IBox.ofInt 0)
    let acc := row.foldl (fun a p => cboxAddScaleNat a p.1 (mVals.getD p.2 zeroC)) zeroC
    let p12 := acc.divNat (10 ^ (trialAngularDeg idx.1 + trialAngularDeg idx.2))
    let p := if idx.1 == idx.2 then p12 else p12.add p12
    let aHi := if idx.1 == idx.2 then p12.normL1Hi else p12.normL1Hi + p12.normL1Hi
    let ps : PsiPairPre := { reM := iboxMid p.re, reR := iboxRad p.re, imM := iboxMid p.im, imR := iboxRad p.im, absHi := aHi }
    let pVal : ℂ := if idx.1 = idx.2 then PsiVal idx.1 idx.2 else PsiVal idx.1 idx.2 + PsiVal idx.2 idx.1
    let pNorm : ℝ := if idx.1 = idx.2 then ‖PsiVal idx.1 idx.2‖ else ‖PsiVal idx.1 idx.2‖ + ‖PsiVal idx.2 idx.1‖
    |pVal.re - (ps.reM : ℝ) / (iScale : ℝ)| ≤ (ps.reR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.reR ∧
    |pVal.im - (ps.imM : ℝ) / (iScale : ℝ)| ≤ (ps.imR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.imR ∧
    0 ≤ pNorm ∧ pNorm ≤ (ps.absHi : ℝ) / (iScale : ℝ) := by
  set zeroC := CBox.ofIBox (IBox.ofInt 0)
  set D := trialAngularDeg idx.1 + trialAngularDeg idx.2
  have hfold : ∀ (xs : List (ℕ × ℕ)) (acc : CBox) (aVal : ℂ),
      (∀ p ∈ xs, p.2 < 77 ∧ (psiMonomExps.getD p.2 []).sum = D) →
      acc.mem aVal →
      (xs.foldl (fun a p => cboxAddScaleNat a p.1 (mVals.getD p.2 zeroC)) acc).mem
        (aVal + ((10 : ℝ) ^ D : ℂ) * (xs.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f (psiMonomExps.getD p.2 []) z)).sum) := by
    intro xs; induction xs with
    | nil => intro acc aVal _ ha; simpa using ha
    | cons p tl ih =>
        intro acc aVal hxs ha
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hp := hxs p (List.mem_cons_self ..)
        have hm := hmVals p.2 hp.1
        rw [hp.2] at hm
        have hstep := cboxAddScaleNat_mem p.1 ha hm
        have hrec := ih _ _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) hstep
        convert hrec using 1; ring
  have hacc := hfold row zeroC 0 (fun p hp => ⟨(hrow_ok p hp).1, (hrow_ok p hp).2.1⟩)
    (by simpa [zeroC] using CBox.mem_ofIBox (IBox.mem_ofInt 0))
  rw [zero_add] at hacc
  set acc := row.foldl (fun a p => cboxAddScaleNat a p.1 (mVals.getD p.2 zeroC)) zeroC
  have hp12 : (acc.divNat (10 ^ D)).mem (PsiVal idx.1 idx.2) := by
    rw [hPsiVal idx.1 idx.2]
    have hsum1 : ((pairTuples39 idx.1 idx.2).map (fun q => (q.1 : ℂ) * blockGenPoly39 N_tr f q.2 z)).sum =
        (row.map (fun p => (p.1 : ℂ) * blockGenPoly39 N_tr f (psiMonomExps.getD p.2 []) z)).sum := by
      have hp := (hperm1.map (fun q => (q.1 : ℂ) * blockGenPoly39 N_tr f q.2 z)).sum_eq
      rw [List.map_map] at hp
      exact hp
    rw [hsum1]
    have h10pos : 0 < 10 ^ D := Nat.pow_pos (by decide)
    have hdiv := CBox.mem_divNat (d := 10 ^ D) h10pos hacc
    convert hdiv using 1
    have hne : ((10 ^ D : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h10pos)
    push_cast; field_simp [hne]
  have hsym : PsiVal idx.2 idx.1 = PsiVal idx.1 idx.2 := by
    rw [hPsiVal idx.2 idx.1, hPsiVal idx.1 idx.2]
    exact (hperm2.map (fun q => (q.1 : ℂ) * blockGenPoly39 N_tr f q.2 z)).sum_eq
  have hPmem : (if idx.1 == idx.2 then acc.divNat (10 ^ D) else (acc.divNat (10 ^ D)).add (acc.divNat (10 ^ D))).mem
      (if idx.1 = idx.2 then PsiVal idx.1 idx.2 else PsiVal idx.1 idx.2 + PsiVal idx.2 idx.1) := by
    rw [hsym]
    by_cases he : idx.1 = idx.2
    · have hb1 : (idx.1 == idx.2) = true := beq_iff_eq.mpr he
      simpa [he, hb1] using hp12
    · have hb1 : (idx.1 == idx.2) = false := beq_false_of_ne he
      simpa [he, hb1] using CBox.mem_add hp12 hp12
  have hPn_nn : 0 ≤ (if idx.1 = idx.2 then ‖PsiVal idx.1 idx.2‖ else ‖PsiVal idx.1 idx.2‖ + ‖PsiVal idx.2 idx.1‖) := by
    split_ifs <;> positivity
  have hPn_le : (if idx.1 = idx.2 then ‖PsiVal idx.1 idx.2‖ else ‖PsiVal idx.1 idx.2‖ + ‖PsiVal idx.2 idx.1‖) ≤
      ((if idx.1 == idx.2 then (acc.divNat (10 ^ D)).normL1Hi
        else (acc.divNat (10 ^ D)).normL1Hi + (acc.divNat (10 ^ D)).normL1Hi : ℤ) : ℝ) / (iScale : ℝ) := by
    rw [hsym]
    by_cases he : idx.1 = idx.2
    · have hb1 : (idx.1 == idx.2) = true := beq_iff_eq.mpr he
      simpa [he, hb1] using CBox.norm_le_normL1Hi hp12
    · have hb1 : (idx.1 == idx.2) = false := beq_false_of_ne he
      simp only [he, hb1, Bool.false_eq_true, ↓reduceIte, Int.cast_add, add_div]
      exact add_le_add (CBox.norm_le_normL1Hi hp12) (CBox.norm_le_normL1Hi hp12)
  have hre := iboxMid_rad_bounds hPmem.1
  have him := iboxMid_rad_bounds hPmem.2
  exact ⟨hre.1, hre.2, him.1, him.2, hPn_nn, hPn_le⟩

private lemma mem_evalPsiPairs66Core {N_tr : ℕ} {f : ℕ → ℝ} {z : ℂ} (mVals : List CBox)
    (hmVals : ∀ i < 77, (mVals.getD i (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ (psiMonomExps.getD i []).sum : ℂ) *
        blockGenPoly39 N_tr f (psiMonomExps.getD i []) z))
    {PsiVal : Fin 11 → Fin 11 → ℂ}
    (hPsiVal : ∀ s₁ s₂, PsiVal s₁ s₂ =
      ((pairTuples39 s₁ s₂).map (fun q => (q.1 : ℂ) * blockGenPoly39 N_tr f q.2 z)).sum)
    {psiPairs : List PsiPairPre} (hpsi : psiPairs = evalPsiPairs66Core mVals) :
    ∀ k (hk : k < upperPairs11.length),
      let ps := psiPairs[k]'(by rw [hpsi, evalPsiPairs66Core_len]; exact hk)
      let idx := upperPairs11[k]'hk
      let pVal : ℂ := if idx.1 = idx.2 then PsiVal idx.1 idx.2 else PsiVal idx.1 idx.2 + PsiVal idx.2 idx.1
      let pNorm : ℝ := if idx.1 = idx.2 then ‖PsiVal idx.1 idx.2‖ else ‖PsiVal idx.1 idx.2‖ + ‖PsiVal idx.2 idx.1‖
      |pVal.re - (ps.reM : ℝ) / (iScale : ℝ)| ≤ (ps.reR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.reR ∧
      |pVal.im - (ps.imM : ℝ) / (iScale : ℝ)| ≤ (ps.imR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.imR ∧
      0 ≤ pNorm ∧ pNorm ≤ (ps.absHi : ℝ) / (iScale : ℝ) := by
  intro k hk
  have hk66 : k < 66 := by rw [upperPairs11_eq_psi, upperPairs11Psi_len] at hk; exact hk
  have hidx_eq : upperPairs11Psi.getD k (⟨0, by decide⟩, ⟨0, by decide⟩) = upperPairs11[k]'hk := by
    rw [List.getD_eq_getElem upperPairs11Psi _ (by rw [upperPairs11Psi_len]; exact hk66)]; rfl
  have hval := psiUpper66_valid k hk66
  rw [hidx_eq] at hval
  rcases hval with ⟨hrow_ok, hperm1, hperm2⟩
  have hps_elem : psiPairs[k]'(by rw [hpsi, evalPsiPairs66Core_len]; exact hk) =
      let idx := upperPairs11[k]'hk
      let row := psiUpper66Table.getD k []
      let zeroC := CBox.ofIBox (IBox.ofInt 0)
      let acc := row.foldl (fun a p => cboxAddScaleNat a p.1 (mVals.getD p.2 zeroC)) zeroC
      let p12 := acc.divNat (10 ^ (trialAngularDeg idx.1 + trialAngularDeg idx.2))
      let p := if idx.1 == idx.2 then p12 else p12.add p12
      let aHi := if idx.1 == idx.2 then p12.normL1Hi else p12.normL1Hi + p12.normL1Hi
      { reM := iboxMid p.re, reR := iboxRad p.re, imM := iboxMid p.im, imR := iboxRad p.im, absHi := aHi } := by
    subst hpsi
    have hrow_eq : psiUpper66Table[k]'(by rw [psiUpper66Table_len]; exact hk66) = psiUpper66Table.getD k [] := by
      rw [List.getD_eq_getElem psiUpper66Table _ (by rw [psiUpper66Table_len]; exact hk66)]
    conv_lhs => unfold evalPsiPairs66Core
    rw [List.getElem_zipWith, hrow_eq]; rfl
  dsimp only
  rw [hps_elem]
  exact mem_evalPsiPairs66Row mVals hmVals hPsiVal (upperPairs11[k]'hk) (psiUpper66Table.getD k []) hrow_ok hperm1 hperm2

lemma mem_evalPsiPairs66Fast {N_tr : ℕ} {f : ℕ → ℝ} {z : ℂ} {Q : List CBox}
    (hQ : ∀ e < 13, (Q.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
      (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr f e z))
    {PsiVal : Fin 11 → Fin 11 → ℂ}
    (hPsiVal : ∀ s₁ s₂, PsiVal s₁ s₂ =
      ((pairTuples39 s₁ s₂).map (fun q => (q.1 : ℂ) * blockGenPoly39 N_tr f q.2 z)).sum)
    {psiPairs : List PsiPairPre} (hpsi : psiPairs = evalPsiPairs66Fast Q) :
    ∀ k (hk : k < upperPairs11.length),
      let ps := psiPairs[k]'(by rw [hpsi, evalPsiPairs66Fast_len]; exact hk)
      let idx := upperPairs11[k]'hk
      let pVal : ℂ := if idx.1 = idx.2 then PsiVal idx.1 idx.2 else PsiVal idx.1 idx.2 + PsiVal idx.2 idx.1
      let pNorm : ℝ := if idx.1 = idx.2 then ‖PsiVal idx.1 idx.2‖ else ‖PsiVal idx.1 idx.2‖ + ‖PsiVal idx.2 idx.1‖
      |pVal.re - (ps.reM : ℝ) / (iScale : ℝ)| ≤ (ps.reR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.reR ∧
      |pVal.im - (ps.imM : ℝ) / (iScale : ℝ)| ≤ (ps.imR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.imR ∧
      0 ≤ pNorm ∧ pNorm ≤ (ps.absHi : ℝ) / (iScale : ℝ) :=
  mem_evalPsiPairs66Core (evalPsiMonoms77 Q) (mem_evalPsiMonoms77 hQ) hPsiVal hpsi

def evalHankelFold66Aux (eReM eImM : List ℤ) (maxEReM maxEReR maxEImM maxEImR : ℤ) :
    List PairConvPre → List PsiPairPre → ℤ → ℤ → ℤ → ℤ × ℤ × ℤ
  | pr :: prs, ps :: pss, accV, accE, accErr =>
      let qRe := dotMidFastMR pr.cM eReM pr.sumCR pr.sumCM maxEReM maxEReR
      let qIm := dotMidFastMR pr.cM eImM pr.sumCR pr.sumCM maxEImM maxEImR
      let vRe := qRe.1 * ps.reM - qIm.1 * ps.imM
      let eRe := (qRe.2 * intAbsFast ps.reM + intAbsFast qRe.1 * ps.reR + qRe.2 * ps.reR) +
                 (qIm.2 * intAbsFast ps.imM + intAbsFast qIm.1 * ps.imR + qIm.2 * ps.imR)
      evalHankelFold66Aux eReM eImM maxEReM maxEReR maxEImM maxEImR prs pss (accV + vRe) (accE + eRe) (accErr + pr.e12 * ps.absHi)
  | _, _, accV, accE, accErr => (accV, accE, accErr)

def finishHankelReMR (maskBox maskAbsGeom : IBox) (res : ℤ × ℤ × ℤ) : IBox :=
  let mainRe := IBox.mk (fdivNat (res.1 - res.2.1) iScaleNat) (cdivNat (res.1 + res.2.1) iScaleNat)
  let errSumBox := IBox.mk 0 (cdivNat res.2.2 iScaleNat)
  let errRad := (maskAbsGeom.mulFast errSumBox).hi
  (maskBox.mulFast mainRe).widen errRad

def evalHankelReMRCore (maskBox maskAbsGeom : IBox) (pairs : List PairConvPre)
    (psiPairs : List PsiPairPre) (eReM eReR eImM eImR : List ℤ) : IBox :=
  finishHankelReMR maskBox maskAbsGeom
    (evalHankelFold66Aux eReM eImM (listMaxAbs eReM) (listMaxNN eReR) (listMaxAbs eImM) (listMaxNN eImR)
      pairs psiPairs 0 0 0)

def evalHankelReMR (maskBox maskAbsGeom : IBox) (pairs : List PairConvPre)
    (psiPairs : List PsiPairPre) (EBox : List CBox) : IBox :=
  evalHankelReMRCore maskBox maskAbsGeom pairs psiPairs
    (EBox.map (fun z : CBox => iboxMid z.re)) (EBox.map (fun z : CBox => iboxRad z.re))
    (EBox.map (fun z : CBox => iboxMid z.im)) (EBox.map (fun z : CBox => iboxRad z.im))

private lemma evalHankelReMR_eq_core (maskBox maskAbsGeom : IBox) (pairs : List PairConvPre)
    (psiPairs : List PsiPairPre) (EBox : List CBox) :
    evalHankelReMR maskBox maskAbsGeom pairs psiPairs EBox =
    evalHankelReMRCore maskBox maskAbsGeom pairs psiPairs
      (EBox.map (fun z : CBox => iboxMid z.re)) (EBox.map (fun z : CBox => iboxRad z.re))
      (EBox.map (fun z : CBox => iboxMid z.im)) (EBox.map (fun z : CBox => iboxRad z.im)) := rfl

private lemma mem_evalHankelFold66Aux (eReM eReR eImM eImR : List ℤ) {M : ℕ}
    {EVal : ℕ → ℂ}
    (heReM : eReM.length = M) (heReR : eReR.length = M)
    (heImM : eImM.length = M) (heImR : eImR.length = M)
    (hERe : ∀ d < M, |(EVal d).re - (eReM.getD d 0 : ℝ) / (iScale : ℝ)| ≤ (eReR.getD d 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ eReR.getD d 0)
    (hEIm : ∀ d < M, |(EVal d).im - (eImM.getD d 0 : ℝ) / (iScale : ℝ)| ≤ (eImR.getD d 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ eImR.getD d 0) :
    ∀ (idxList : List (Fin 11 × Fin 11)) (prs : List PairConvPre) (pss : List PsiPairPre)
      (accV accE accErr : ℤ) (x0 err0 : ℝ)
      (cFn : Fin 11 → Fin 11 → ℕ → ℝ) (PVal : Fin 11 → Fin 11 → ℂ)
      (Eerr : Fin 11 → Fin 11 → ℝ) (Pnorm : Fin 11 → Fin 11 → ℝ),
      (hpr : prs.length = idxList.length) → (hps : pss.length = idxList.length) →
      |x0 - (accV : ℝ) / ((iScale : ℝ) * (iScale : ℝ))| ≤ (accE : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) →
      err0 ≤ (accErr : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) →
      (∀ k (hk : k < idxList.length),
        let pr := prs[k]'(by omega)
        let ps := pss[k]'(by omega)
        let idx := idxList[k]'hk
        pr.cM.length = M ∧ pr.cR.length = M ∧
        pr.sumCR = pr.cR.sum ∧
        pr.sumCM = (List.zipWith (fun a ar => intAbsFast a + ar) pr.cM pr.cR).sum ∧
        (∀ d < M, |cFn idx.1 idx.2 d - (pr.cM.getD d 0 : ℝ) / (iScale : ℝ)| ≤ (pr.cR.getD d 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ pr.cR.getD d 0) ∧
        0 ≤ Eerr idx.1 idx.2 ∧ Eerr idx.1 idx.2 ≤ (pr.e12 : ℝ) / (iScale : ℝ) ∧
        |(PVal idx.1 idx.2).re - (ps.reM : ℝ) / (iScale : ℝ)| ≤ (ps.reR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.reR ∧
        |(PVal idx.1 idx.2).im - (ps.imM : ℝ) / (iScale : ℝ)| ≤ (ps.imR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.imR ∧
        0 ≤ Pnorm idx.1 idx.2 ∧ Pnorm idx.1 idx.2 ≤ (ps.absHi : ℝ) / (iScale : ℝ)) →
      let res := evalHankelFold66Aux eReM eImM (listMaxAbs eReM) (listMaxNN eReR) (listMaxAbs eImM) (listMaxNN eImR) prs pss accV accE accErr
      |(x0 + (idxList.map (fun idx => ((∑ d ∈ Finset.range M, (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re)).sum) -
        (res.1 : ℝ) / ((iScale : ℝ) * (iScale : ℝ))| ≤ (res.2.1 : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) ∧
      err0 + (idxList.map (fun idx => Eerr idx.1 idx.2 * Pnorm idx.1 idx.2)).sum ≤
        (res.2.2 : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
  intro idxList
  induction idxList with
  | nil =>
      intro prs pss accV accE accErr x0 err0 _ _ _ _ hpr hps hacc herr _
      cases prs with
      | cons _ _ => simp at hpr
      | nil =>
      cases pss with
      | cons _ _ => simp at hps
      | nil =>
        simp [evalHankelFold66Aux, hacc, herr]
  | cons idx tl ih =>
      intro prs pss accV accE accErr x0 err0 cFn PVal Eerr Pnorm hpr hps hacc herr hall
      cases prs with
      | nil => simp at hpr
      | cons pr prt =>
      cases pss with
      | nil => simp at hps
      | cons ps pst =>
        simp only [evalHankelFold66Aux, List.map_cons, List.sum_cons]
        have h0 := hall 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        rcases h0 with ⟨hcM, hcR, hsumCR, hsumCM, hc_mem, hEerr_nn, hEerr_le, hPre, hPre_nn, hPim, hPim_nn, hPn_nn, hPn_le⟩
        have hqRe := mem_dotMidFastMR hcM hcR heReM heReR hc_mem hERe
        have hqIm := mem_dotMidFastMR hcM hcR heImM heImR hc_mem hEIm
        rw [← hsumCR, ← hsumCM] at hqRe hqIm
        set qRe := dotMidFastMR pr.cM eReM pr.sumCR pr.sumCM (listMaxAbs eReM) (listMaxNN eReR)
        set qIm := dotMidFastMR pr.cM eImM pr.sumCR pr.sumCM (listMaxAbs eImM) (listMaxNN eImR)
        have hprodRe := two_factor_mr_err hqRe.1 hqRe.2 hPre hPre_nn
        have hprodIm := two_factor_mr_err hqIm.1 hqIm.2 hPim hPim_nn
        have hQ_re : (∑ d ∈ Finset.range M, (cFn idx.1 idx.2 d : ℂ) * EVal d).re =
            ∑ d ∈ Finset.range M, cFn idx.1 idx.2 d * (EVal d).re := by
          simp [Complex.re_sum]
        have hQ_im : (∑ d ∈ Finset.range M, (cFn idx.1 idx.2 d : ℂ) * EVal d).im =
            ∑ d ∈ Finset.range M, cFn idx.1 idx.2 d * (EVal d).im := by
          simp [Complex.im_sum]
        have hterm_re : (((∑ d ∈ Finset.range M, (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re) =
            (∑ d ∈ Finset.range M, cFn idx.1 idx.2 d * (EVal d).re) * (PVal idx.1 idx.2).re -
            (∑ d ∈ Finset.range M, cFn idx.1 idx.2 d * (EVal d).im) * (PVal idx.1 idx.2).im := by
          rw [Complex.mul_re, hQ_re, hQ_im]
        set vRe := qRe.1 * ps.reM - qIm.1 * ps.imM
        set eRe := (qRe.2 * intAbsFast ps.reM + intAbsFast qRe.1 * ps.reR + qRe.2 * ps.reR) +
                   (qIm.2 * intAbsFast ps.imM + intAbsFast qIm.1 * ps.imR + qIm.2 * ps.imR)
        have hstep_re : |(((∑ d ∈ Finset.range M, (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re) -
            (vRe : ℝ) / ((iScale : ℝ) * (iScale : ℝ))| ≤ (eRe : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
          rw [hterm_re]
          have hsub : ((∑ d ∈ Finset.range M, cFn idx.1 idx.2 d * (EVal d).re) * (PVal idx.1 idx.2).re -
              (∑ d ∈ Finset.range M, cFn idx.1 idx.2 d * (EVal d).im) * (PVal idx.1 idx.2).im) -
              (vRe : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) =
              ((∑ d ∈ Finset.range M, cFn idx.1 idx.2 d * (EVal d).re) * (PVal idx.1 idx.2).re -
                ((qRe.1 * ps.reM : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ))) -
              ((∑ d ∈ Finset.range M, cFn idx.1 idx.2 d * (EVal d).im) * (PVal idx.1 idx.2).im -
                ((qIm.1 * ps.imM : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ))) := by
            dsimp [vRe]; push_cast; ring
          rw [hsub]
          have hr : (eRe : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) =
              ((qRe.2 * intAbsFast ps.reM + intAbsFast qRe.1 * ps.reR + qRe.2 * ps.reR : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) +
              ((qIm.2 * intAbsFast ps.imM + intAbsFast qIm.1 * ps.imR + qIm.2 * ps.imR : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
            dsimp [eRe]; push_cast; ring
          rw [hr]
          exact (abs_sub _ _).trans (add_le_add hprodRe hprodIm)
        have hacc' : |(x0 + ((∑ d ∈ Finset.range M, (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re) -
            ((accV + vRe : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ))| ≤
            ((accE + eRe : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
          have heq : (x0 + ((∑ d ∈ Finset.range M, (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re) -
              ((accV + vRe : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) =
              (x0 - (accV : ℝ) / ((iScale : ℝ) * (iScale : ℝ))) +
              (((∑ d ∈ Finset.range M, (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re -
                (vRe : ℝ) / ((iScale : ℝ) * (iScale : ℝ))) := by
            push_cast; ring
          rw [heq]
          have hr : ((accE + eRe : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) =
              (accE : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) + (eRe : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
            push_cast; ring
          rw [hr]
          exact (abs_add_le _ _).trans (add_le_add hacc hstep_re)
        have herr' : err0 + Eerr idx.1 idx.2 * Pnorm idx.1 idx.2 ≤
            ((accErr + pr.e12 * ps.absHi : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
          have hmul : Eerr idx.1 idx.2 * Pnorm idx.1 idx.2 ≤
              ((pr.e12 * ps.absHi : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
            have h1 := mul_le_mul hEerr_le hPn_le hPn_nn (hEerr_nn.trans hEerr_le)
            convert h1 using 1; push_cast; ring
          have hr : ((accErr + pr.e12 * ps.absHi : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) =
              (accErr : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) +
              ((pr.e12 * ps.absHi : ℤ) : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
            push_cast; ring
          rw [hr]; exact add_le_add herr hmul
        have hrec := ih prt pst (accV + vRe) (accE + eRe) (accErr + pr.e12 * ps.absHi)
          (x0 + ((∑ d ∈ Finset.range M, (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re)
          (err0 + Eerr idx.1 idx.2 * Pnorm idx.1 idx.2) cFn PVal Eerr Pnorm
          (by simpa using hpr) (by simpa using hps) hacc' herr'
          (fun k hk => by
            have h := hall (k + 1) (Nat.succ_lt_succ hk)
            simp only [List.getElem_cons_succ] at h
            exact h)
        simpa [add_assoc] using hrec

private lemma mr_hankel_main_eq {a b rc W L m : ℕ} (maskVal : ℝ)
    (cFn : Fin 11 → Fin 11 → ℕ → ℝ) (hcSym : ∀ s₁ s₂ d, cFn s₂ s₁ d = cFn s₁ s₂ d)
    (PsiVal : Fin 11 → Fin 11 → ℂ) :
    let EVal : ℕ → ℂ := fun d =>
      ∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))
    let PVal : Fin 11 → Fin 11 → ℂ := fun s₁ s₂ =>
      if s₁ = s₂ then PsiVal s₁ s₂ else PsiVal s₁ s₂ + PsiVal s₂ s₁
    maskVal * (upperPairs11.map (fun idx => ((∑ d ∈ Finset.range (2 * L - 1), (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re)).sum =
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b,
          ((maskVal * ∑ d ∈ Finset.range (2 * L - 1), cFn s₁ s₂ d * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂).re := by
  intro EVal PVal
  have hmain_eq : (upperPairs11.map (fun idx => ((∑ d ∈ Finset.range (2 * L - 1), (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re)).sum =
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b,
          ((∑ d ∈ Finset.range (2 * L - 1), cFn s₁ s₂ d * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂).re := by
    have hre_list : ∀ (l : List ℂ), l.sum.re = (l.map Complex.re).sum := by
      intro l; induction l with | nil => simp | cons x xs ih => simp [ih]
    have hFsym : ∀ s₁ s₂,
        (∑ d ∈ Finset.range (2 * L - 1), (cFn s₂ s₁ d : ℂ) * EVal d) =
        (∑ d ∈ Finset.range (2 * L - 1), (cFn s₁ s₂ d : ℂ) * EVal d) := by
      intro s₁ s₂; refine Finset.sum_congr rfl fun d _ => by rw [hcSym s₁ s₂ d]
    have hsym := sum_fin11_upperPairs11_complex (fun s₁ s₂ => ∑ d ∈ Finset.range (2 * L - 1), (cFn s₁ s₂ d : ℂ) * EVal d) PsiVal hFsym
    have hre_sym := congrArg Complex.re hsym
    rw [hre_list, List.map_map] at hre_sym
    have hmap_eq : upperPairs11.map (fun idx => ((∑ d ∈ Finset.range (2 * L - 1), (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re) =
        upperPairs11.map (Complex.re ∘ fun idx => (∑ d ∈ Finset.range (2 * L - 1), (cFn idx.1 idx.2 d : ℂ) * EVal d) *
          (if idx.1 = idx.2 then PsiVal idx.1 idx.2 else PsiVal idx.1 idx.2 + PsiVal idx.2 idx.1)) :=
      List.map_congr_left fun _ _ => rfl
    rw [hmap_eq, ← hre_sym]
    refine congrArg Complex.re (Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_)
    congr 1
    dsimp only [EVal]
    trans ∑ d ∈ Finset.range (2 * L - 1), ∑ r ∈ Finset.Ico a b,
        (cFn s₁ s₂ d : ℂ) * (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by push_cast; ring
  rw [hmain_eq]
  set S : ℂ := ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
      (∑ r ∈ Finset.Ico a b,
        ((∑ d ∈ Finset.range (2 * L - 1), cFn s₁ s₂ d * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
      PsiVal s₁ s₂
  have hcmul : ((maskVal : ℂ) * S).re = maskVal * S.re := by
    rw [Complex.mul_re]; simp
  rw [← hcmul]
  refine congrArg Complex.re ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ => by push_cast; ring

private lemma mr_hankel_diff_le {a b rc W L m : ℕ}
    {maskVal : ℝ} {maskBox : IBox} (hmask : maskBox.mem maskVal)
    {pairFn : Fin 11 → Fin 11 → ℕ → ℝ}
    {cFn : Fin 11 → Fin 11 → ℕ → ℝ}
    {Eerr : Fin 11 → Fin 11 → ℝ} (hEerr_nn : ∀ s₁ s₂, 0 ≤ Eerr s₁ s₂)
    (happrox : ∀ s₁ s₂, ∀ r ∈ Finset.Ico a b,
      |pairFn s₁ s₂ r - ∑ d ∈ Finset.range (2 * L - 1), cFn s₁ s₂ d * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d| ≤
        Eerr s₁ s₂)
    (PsiVal : Fin 11 → Fin 11 → ℂ) :
    |(∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b, ((maskVal * pairFn s₁ s₂ r : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂).re -
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b,
          ((maskVal * ∑ d ∈ Finset.range (2 * L - 1), cFn s₁ s₂ d * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂).re| ≤
      ((maskBox.absHi : ℝ) / (iScale : ℝ)) * (∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, Eerr s₁ s₂ * ‖PsiVal s₁ s₂‖) := by
  have herr_nn_sum : 0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, Eerr s₁ s₂ * ‖PsiVal s₁ s₂‖ :=
    Finset.sum_nonneg fun s₁ _ => Finset.sum_nonneg fun s₂ _ => mul_nonneg (hEerr_nn s₁ s₂) (norm_nonneg _)
  have hre_le : ∀ z₁ z₂ : ℂ, |z₁.re - z₂.re| ≤ ‖z₁ - z₂‖ := fun z₁ z₂ => by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (z₁ - z₂)
  refine (hre_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ s₁ : Fin 11, _‖
      ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          ‖(∑ r ∈ Finset.Ico a b,
            ((maskVal * (pairFn s₁ s₂ r - ∑ d ∈ Finset.range (2 * L - 1), cFn s₁ s₂ d * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
          PsiVal s₁ s₂‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s₁ _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s₂ _ => le_of_eq ?_)
        congr 1; rw [← sub_mul, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    _ ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (|maskVal| * Eerr s₁ s₂ * (∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ)))) * ‖PsiVal s₁ s₂‖ := by
        refine Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_exp]
        have hroot : ‖rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))‖ = 1 := by
          rw [norm_zpow, rootOfUnity_norm, one_zpow]
        have hre_exp : (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)).re = (7 / 20000 : ℝ) * (r : ℝ) := by simp
        rw [hroot, mul_one, hre_exp]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (happrox s₁ s₂ r hr) (abs_nonneg _))
          (Real.exp_nonneg _)
    _ = |maskVal| * (∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, Eerr s₁ s₂ * ‖PsiVal s₁ s₂‖) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂ _ => by ring
    _ ≤ ((maskBox.absHi : ℝ) / (iScale : ℝ)) * (∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, Eerr s₁ s₂ * ‖PsiVal s₁ s₂‖) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (IBox.abs_le_absHi hmask)
            (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)) herr_nn_sum

private lemma mem_evalHankelReMR_combine {maskVal mainVal targetVal errSum geomVal : ℝ}
    {maskBox maskAbsGeom : IBox} {res : ℤ × ℤ × ℤ}
    (hmask : maskBox.mem maskVal)
    (hmag : maskAbsGeom.mem (((maskBox.absHi : ℝ) / (iScale : ℝ)) * geomVal))
    (herr_nn : 0 ≤ errSum)
    (hres1 : |mainVal - (res.1 : ℝ) / ((iScale : ℝ) * (iScale : ℝ))| ≤ (res.2.1 : ℝ) / ((iScale : ℝ) * (iScale : ℝ)))
    (hres2 : errSum ≤ (res.2.2 : ℝ) / ((iScale : ℝ) * (iScale : ℝ)))
    (hdiff : |targetVal - maskVal * mainVal| ≤ ((maskBox.absHi : ℝ) / (iScale : ℝ)) * geomVal * errSum) :
    ((maskBox.mulFast (IBox.mk (fdivNat (res.1 - res.2.1) iScaleNat) (cdivNat (res.1 + res.2.1) iScaleNat))).widen
      ((maskAbsGeom.mulFast (IBox.mk 0 (cdivNat res.2.2 iScaleNat))).hi)).mem targetVal := by
  have h1 : |mainVal - (res.1 : ℝ) / ((iScale : ℝ) * (iScaleNat : ℝ))| ≤
      (res.2.1 : ℝ) / ((iScale : ℝ) * (iScaleNat : ℝ)) := by
    rw [iScaleNat_cast_real]; exact hres1
  have hmain_re : (IBox.mk (fdivNat (res.1 - res.2.1) iScaleNat) (cdivNat (res.1 + res.2.1) iScaleNat)).mem mainVal :=
    ibox_of_scaled_err iScaleNat_pos h1
  have hmask_main := IBox.mem_mulFast hmask hmain_re
  have herr_box_mem : (IBox.mk 0 (cdivNat res.2.2 iScaleNat)).mem errSum := by
    refine ⟨by simpa using herr_nn, ?_⟩
    refine hres2.trans ?_
    have hc := real_le_cdivNat res.2.2 iScaleNat_pos
    rw [iScaleNat_cast_real] at hc
    have hc2 := div_le_div_of_nonneg_right hc iScale_pos.le
    rwa [div_div] at hc2
  have hrad_mem := IBox.mem_mulFast hmag herr_box_mem
  exact IBox.mem_widen hmask_main (hdiff.trans hrad_mem.2)

private lemma getD_map_eq {α β : Type*} (l : List α) (f : α → β) (d : ℕ) (x0 : α) (y0 : β)
    (hd : d < l.length) :
    (l.map f).getD d y0 = f (l.getD d x0) := by
  rw [List.getD_eq_getElem _ _ (by simp [hd]), List.getD_eq_getElem _ _ hd, List.getElem_map]

private lemma mem_evalHankelReMR_inner {a b rc W L m : ℕ}
    (U : List (Fin 11 × Fin 11))
    {maskVal : ℝ} {maskBox maskAbsGeom : IBox} (hmask : maskBox.mem maskVal)
    (hmag : maskAbsGeom.mem (((maskBox.absHi : ℝ) / (iScale : ℝ)) * (∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ)))))
    {pairFn : Fin 11 → Fin 11 → ℕ → ℝ}
    {cFn : Fin 11 → Fin 11 → ℕ → ℝ}
    {Eerr : Fin 11 → Fin 11 → ℝ}
    (hEerr_nn : ∀ s₁ s₂, 0 ≤ Eerr s₁ s₂)
    (happrox : ∀ s₁ s₂, ∀ r ∈ Finset.Ico a b,
      |pairFn s₁ s₂ r - ∑ d ∈ Finset.range (2 * L - 1), cFn s₁ s₂ d * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d| ≤
        Eerr s₁ s₂)
    {pairs : List PairConvPre} (hpairs_len : pairs.length = U.length)
    (hpairs_ok : ∀ k (hk : k < U.length),
      let pr := pairs[k]'(by omega)
      let idx := U[k]'hk
      pr.cM.length = 2 * L - 1 ∧ pr.cR.length = 2 * L - 1 ∧
      pr.sumCR = pr.cR.sum ∧
      pr.sumCM = (List.zipWith (fun a ar => intAbsFast a + ar) pr.cM pr.cR).sum ∧
      (∀ d < 2 * L - 1, |cFn idx.1 idx.2 d - (pr.cM.getD d 0 : ℝ) / (iScale : ℝ)| ≤ (pr.cR.getD d 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ pr.cR.getD d 0) ∧
      Eerr idx.1 idx.2 ≤ (pr.e12 : ℝ) / (iScale : ℝ))
    {PsiVal : Fin 11 → Fin 11 → ℂ} {psiPairs : List PsiPairPre}
    (hpsi_len : psiPairs.length = U.length)
    (hpsi_ok : ∀ k (hk : k < U.length),
      let ps := psiPairs[k]'(by omega)
      let idx := U[k]'hk
      let pVal : ℂ := if idx.1 = idx.2 then PsiVal idx.1 idx.2 else PsiVal idx.1 idx.2 + PsiVal idx.2 idx.1
      let pNorm : ℝ := if idx.1 = idx.2 then ‖PsiVal idx.1 idx.2‖ else ‖PsiVal idx.1 idx.2‖ + ‖PsiVal idx.2 idx.1‖
      |pVal.re - (ps.reM : ℝ) / (iScale : ℝ)| ≤ (ps.reR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.reR ∧
      |pVal.im - (ps.imM : ℝ) / (iScale : ℝ)| ≤ (ps.imR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.imR ∧
      0 ≤ pNorm ∧ pNorm ≤ (ps.absHi : ℝ) / (iScale : ℝ))
    (hmain_sum :
      let EVal : ℕ → ℂ := fun d =>
        ∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))
      let PVal : Fin 11 → Fin 11 → ℂ := fun s₁ s₂ =>
        if s₁ = s₂ then PsiVal s₁ s₂ else PsiVal s₁ s₂ + PsiVal s₂ s₁
      maskVal * (U.map (fun idx => ((∑ d ∈ Finset.range (2 * L - 1), (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re)).sum =
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b,
            ((maskVal * ∑ d ∈ Finset.range (2 * L - 1), cFn s₁ s₂ d * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
          PsiVal s₁ s₂).re)
    (herr_sum :
      ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, Eerr s₁ s₂ * ‖PsiVal s₁ s₂‖ =
        (U.map (fun idx => Eerr idx.1 idx.2 *
          (if idx.1 = idx.2 then ‖PsiVal idx.1 idx.2‖ else ‖PsiVal idx.1 idx.2‖ + ‖PsiVal idx.2 idx.1‖))).sum)
    (eReM eReR eImM eImR : List ℤ)
    (heReM : eReM.length = 2 * L - 1) (heReR : eReR.length = 2 * L - 1)
    (heImM : eImM.length = 2 * L - 1) (heImR : eImR.length = 2 * L - 1)
    (hERe : ∀ d < 2 * L - 1,
      |(∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))).re -
        (eReM.getD d 0 : ℝ) / (iScale : ℝ)| ≤ (eReR.getD d 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ eReR.getD d 0)
    (hEIm : ∀ d < 2 * L - 1,
      |(∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))).im -
        (eImM.getD d 0 : ℝ) / (iScale : ℝ)| ≤ (eImR.getD d 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ eImR.getD d 0) :
    (evalHankelReMRCore maskBox maskAbsGeom pairs psiPairs eReM eReR eImM eImR).mem
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b, ((maskVal * pairFn s₁ s₂ r : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂).re := by
  set EVal : ℕ → ℂ := fun d =>
    ∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
      (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))
  set PVal : Fin 11 → Fin 11 → ℂ := fun s₁ s₂ =>
    if s₁ = s₂ then PsiVal s₁ s₂ else PsiVal s₁ s₂ + PsiVal s₂ s₁
  set Pnorm : Fin 11 → Fin 11 → ℝ := fun s₁ s₂ =>
    if s₁ = s₂ then ‖PsiVal s₁ s₂‖ else ‖PsiVal s₁ s₂‖ + ‖PsiVal s₂ s₁‖
  have hfold := mem_evalHankelFold66Aux eReM eReR eImM eImR (M := 2 * L - 1) (EVal := EVal)
    heReM heReR heImM heImR hERe hEIm U pairs psiPairs 0 0 0 0 0 cFn PVal Eerr Pnorm
    hpairs_len hpsi_len (by simp) (by simp) (fun k hk => by
      have hp := hpairs_ok k hk
      have hps := hpsi_ok k hk
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hEerr_nn (U[k]'hk).1 (U[k]'hk).2,
        hp.2.2.2.2.2, hps.1, hps.2.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2.1, hps.2.2.2.2.2⟩)
  rw [zero_add, zero_add] at hfold
  have herr_nn_sum : 0 ≤ ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, Eerr s₁ s₂ * ‖PsiVal s₁ s₂‖ :=
    Finset.sum_nonneg fun s₁ _ => Finset.sum_nonneg fun s₂ _ => mul_nonneg (hEerr_nn s₁ s₂) (norm_nonneg _)
  have hres2 : ∑ s₁ : Fin 11, ∑ s₂ : Fin 11, Eerr s₁ s₂ * ‖PsiVal s₁ s₂‖ ≤
      ((evalHankelFold66Aux eReM eImM (listMaxAbs eReM) (listMaxNN eReR) (listMaxAbs eImM) (listMaxNN eImR) pairs psiPairs 0 0 0).2.2 : ℝ) / ((iScale : ℝ) * (iScale : ℝ)) := by
    rw [herr_sum]; exact hfold.2
  have hdiff : |(∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b, ((maskVal * pairFn s₁ s₂ r : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂).re -
      maskVal * (U.map (fun idx => ((∑ d ∈ Finset.range (2 * L - 1), (cFn idx.1 idx.2 d : ℂ) * EVal d) * PVal idx.1 idx.2).re)).sum| ≤
      ((maskBox.absHi : ℝ) / (iScale : ℝ)) * (∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ))) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11, Eerr s₁ s₂ * ‖PsiVal s₁ s₂‖) := by
    rw [hmain_sum]
    exact mr_hankel_diff_le hmask hEerr_nn happrox PsiVal
  unfold evalHankelReMRCore finishHankelReMR
  exact mem_evalHankelReMR_combine hmask hmag herr_nn_sum hfold.1 hres2 hdiff

private lemma mr_hERe_of_hE {M : ℕ} {EVal : ℕ → ℂ} {EBox : List CBox}
    (hE_len : EBox.length = M)
    (hE : ∀ d < M, (EBox.getD d (CBox.ofIBox (IBox.ofInt 0))).mem (EVal d)) :
    (∀ d < M, |(EVal d).re - ((EBox.map (fun z : CBox => iboxMid z.re)).getD d 0 : ℝ) / (iScale : ℝ)| ≤
      ((EBox.map (fun z : CBox => iboxRad z.re)).getD d 0 : ℝ) / (iScale : ℝ) ∧
      0 ≤ (EBox.map (fun z : CBox => iboxRad z.re)).getD d 0) ∧
    (∀ d < M, |(EVal d).im - ((EBox.map (fun z : CBox => iboxMid z.im)).getD d 0 : ℝ) / (iScale : ℝ)| ≤
      ((EBox.map (fun z : CBox => iboxRad z.im)).getD d 0 : ℝ) / (iScale : ℝ) ∧
      0 ≤ (EBox.map (fun z : CBox => iboxRad z.im)).getD d 0) := by
  constructor
  · intro d hd
    rw [getD_map_eq EBox (fun z : CBox => iboxMid z.re) d (CBox.ofIBox (IBox.ofInt 0)) 0 (by omega),
        getD_map_eq EBox (fun z : CBox => iboxRad z.re) d (CBox.ofIBox (IBox.ofInt 0)) 0 (by omega)]
    exact iboxMid_rad_bounds (hE d hd).1
  · intro d hd
    rw [getD_map_eq EBox (fun z : CBox => iboxMid z.im) d (CBox.ofIBox (IBox.ofInt 0)) 0 (by omega),
        getD_map_eq EBox (fun z : CBox => iboxRad z.im) d (CBox.ofIBox (IBox.ofInt 0)) 0 (by omega)]
    exact iboxMid_rad_bounds (hE d hd).2

private lemma mr_hpsi_of_hPsi {PsiVal : Fin 11 → Fin 11 → ℂ} {psiMat : List (List CBox)}
    (hPsi : ∀ s₁ s₂, (psiMatLookup psiMat s₁ s₂).mem (PsiVal s₁ s₂)) :
    ∀ k (hk : k < upperPairs11.length),
      let ps := (mkPsiPairs66 psiMat)[k]'(by unfold mkPsiPairs66; rw [List.length_map]; exact hk)
      let idx := upperPairs11[k]'hk
      let pVal : ℂ := if idx.1 = idx.2 then PsiVal idx.1 idx.2 else PsiVal idx.1 idx.2 + PsiVal idx.2 idx.1
      let pNorm : ℝ := if idx.1 = idx.2 then ‖PsiVal idx.1 idx.2‖ else ‖PsiVal idx.1 idx.2‖ + ‖PsiVal idx.2 idx.1‖
      |pVal.re - (ps.reM : ℝ) / (iScale : ℝ)| ≤ (ps.reR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.reR ∧
      |pVal.im - (ps.imM : ℝ) / (iScale : ℝ)| ≤ (ps.imR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.imR ∧
      0 ≤ pNorm ∧ pNorm ≤ (ps.absHi : ℝ) / (iScale : ℝ) := by
  intro k hk
  set idx := upperPairs11[k]'hk
  have hps_elem : (mkPsiPairs66 psiMat)[k]'(by rw [mkPsiPairs66, List.length_map]; exact hk) =
      let p12 := psiMatLookup psiMat idx.1 idx.2
      let p := if idx.1 == idx.2 then p12 else p12.add (psiMatLookup psiMat idx.2 idx.1)
      let aHi := if idx.1 == idx.2 then p12.normL1Hi else p12.normL1Hi + (psiMatLookup psiMat idx.2 idx.1).normL1Hi
      { reM := iboxMid p.re, reR := iboxRad p.re, imM := iboxMid p.im, imR := iboxRad p.im, absHi := aHi } := by
    unfold mkPsiPairs66; rw [List.getElem_map]
  have hPmem : (if idx.1 == idx.2 then psiMatLookup psiMat idx.1 idx.2
      else (psiMatLookup psiMat idx.1 idx.2).add (psiMatLookup psiMat idx.2 idx.1)).mem
      (if idx.1 = idx.2 then PsiVal idx.1 idx.2 else PsiVal idx.1 idx.2 + PsiVal idx.2 idx.1) := by
    by_cases he : idx.1 = idx.2
    · have hb1 : (idx.1 == idx.2) = true := beq_iff_eq.mpr he
      simpa [he, hb1] using hPsi idx.1 idx.2
    · have hb1 : (idx.1 == idx.2) = false := beq_false_of_ne he
      simpa [he, hb1] using CBox.mem_add (hPsi idx.1 idx.2) (hPsi idx.2 idx.1)
  have hPn_nn : 0 ≤ (if idx.1 = idx.2 then ‖PsiVal idx.1 idx.2‖ else ‖PsiVal idx.1 idx.2‖ + ‖PsiVal idx.2 idx.1‖) := by
    split_ifs <;> positivity
  have hPn_le : (if idx.1 = idx.2 then ‖PsiVal idx.1 idx.2‖ else ‖PsiVal idx.1 idx.2‖ + ‖PsiVal idx.2 idx.1‖) ≤
      ((if idx.1 == idx.2 then (psiMatLookup psiMat idx.1 idx.2).normL1Hi
        else (psiMatLookup psiMat idx.1 idx.2).normL1Hi + (psiMatLookup psiMat idx.2 idx.1).normL1Hi : ℤ) : ℝ) / (iScale : ℝ) := by
    by_cases he : idx.1 = idx.2
    · have hb1 : (idx.1 == idx.2) = true := beq_iff_eq.mpr he
      simpa [he, hb1] using CBox.norm_le_normL1Hi (hPsi idx.1 idx.2)
    · have hb1 : (idx.1 == idx.2) = false := beq_false_of_ne he
      simp only [he, hb1, Bool.false_eq_true, ↓reduceIte, Int.cast_add, add_div]
      exact add_le_add (CBox.norm_le_normL1Hi (hPsi idx.1 idx.2)) (CBox.norm_le_normL1Hi (hPsi idx.2 idx.1))
  have hre := iboxMid_rad_bounds hPmem.1
  have him := iboxMid_rad_bounds hPmem.2
  rw [hps_elem]
  exact ⟨hre.1, hre.2, him.1, him.2, hPn_nn, hPn_le⟩

private lemma mem_evalHankelReMR_of_psiPairs {a b rc W L m : ℕ}
    {maskVal : ℝ} {maskBox maskAbsGeom : IBox} (hmask : maskBox.mem maskVal)
    (hmag : maskAbsGeom.mem (((maskBox.absHi : ℝ) / (iScale : ℝ)) * (∑ r ∈ Finset.Ico a b, Real.exp ((7 / 20000 : ℝ) * (r : ℝ)))))
    {pairFn : Fin 11 → Fin 11 → ℕ → ℝ}
    {cFn : Fin 11 → Fin 11 → ℕ → ℝ} (hcSym : ∀ s₁ s₂ d, cFn s₂ s₁ d = cFn s₁ s₂ d)
    {Eerr : Fin 11 → Fin 11 → ℝ} (hEsym : ∀ s₁ s₂, Eerr s₂ s₁ = Eerr s₁ s₂)
    (hEerr_nn : ∀ s₁ s₂, 0 ≤ Eerr s₁ s₂)
    (happrox : ∀ s₁ s₂, ∀ r ∈ Finset.Ico a b,
      |pairFn s₁ s₂ r - ∑ d ∈ Finset.range (2 * L - 1), cFn s₁ s₂ d * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d| ≤
        Eerr s₁ s₂)
    {pairs : List PairConvPre} (hpairs_len : pairs.length = upperPairs11.length)
    (hpairs_ok : ∀ k (hk : k < upperPairs11.length),
      let pr := pairs[k]'(by omega)
      let idx := upperPairs11[k]'hk
      pr.cM.length = 2 * L - 1 ∧ pr.cR.length = 2 * L - 1 ∧
      pr.sumCR = pr.cR.sum ∧
      pr.sumCM = (List.zipWith (fun a ar => intAbsFast a + ar) pr.cM pr.cR).sum ∧
      (∀ d < 2 * L - 1, |cFn idx.1 idx.2 d - (pr.cM.getD d 0 : ℝ) / (iScale : ℝ)| ≤ (pr.cR.getD d 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ pr.cR.getD d 0) ∧
      Eerr idx.1 idx.2 ≤ (pr.e12 : ℝ) / (iScale : ℝ))
    {PsiVal : Fin 11 → Fin 11 → ℂ} {psiPairs : List PsiPairPre}
    (hpsi_len : psiPairs.length = upperPairs11.length)
    (hpsi_ok : ∀ k (hk : k < upperPairs11.length),
      let ps := psiPairs[k]'(by omega)
      let idx := upperPairs11[k]'hk
      let pVal : ℂ := if idx.1 = idx.2 then PsiVal idx.1 idx.2 else PsiVal idx.1 idx.2 + PsiVal idx.2 idx.1
      let pNorm : ℝ := if idx.1 = idx.2 then ‖PsiVal idx.1 idx.2‖ else ‖PsiVal idx.1 idx.2‖ + ‖PsiVal idx.2 idx.1‖
      |pVal.re - (ps.reM : ℝ) / (iScale : ℝ)| ≤ (ps.reR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.reR ∧
      |pVal.im - (ps.imM : ℝ) / (iScale : ℝ)| ≤ (ps.imR : ℝ) / (iScale : ℝ) ∧ 0 ≤ ps.imR ∧
      0 ≤ pNorm ∧ pNorm ≤ (ps.absHi : ℝ) / (iScale : ℝ))
    {EBox : List CBox} (hE_len : EBox.length = 2 * L - 1)
    (hE : ∀ d < 2 * L - 1, (EBox.getD d (CBox.ofIBox (IBox.ofInt 0))).mem
      (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))) :
    (evalHankelReMR maskBox maskAbsGeom pairs psiPairs EBox).mem
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b, ((maskVal * pairFn s₁ s₂ r : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂).re := by
  have hE2 := mr_hERe_of_hE hE_len hE
  have hmain := @mr_hankel_main_eq a b rc W L m maskVal cFn hcSym PsiVal
  have herr := sum_fin11_upperPairs11_real Eerr (fun s₁ s₂ => ‖PsiVal s₁ s₂‖) hEsym
  have hlen1 : (EBox.map (fun z : CBox => iboxMid z.re)).length = 2 * L - 1 := by rw [List.length_map]; exact hE_len
  have hlen2 : (EBox.map (fun z : CBox => iboxRad z.re)).length = 2 * L - 1 := by rw [List.length_map]; exact hE_len
  have hlen3 : (EBox.map (fun z : CBox => iboxMid z.im)).length = 2 * L - 1 := by rw [List.length_map]; exact hE_len
  have hlen4 : (EBox.map (fun z : CBox => iboxRad z.im)).length = 2 * L - 1 := by rw [List.length_map]; exact hE_len
  exact Eq.mp
    (congrArg (fun bx : IBox => bx.mem
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b, ((maskVal * pairFn s₁ s₂ r : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂).re)
      (evalHankelReMR_eq_core maskBox maskAbsGeom pairs psiPairs EBox).symm)
    (@mem_evalHankelReMR_inner a b rc W L m upperPairs11
      maskVal maskBox maskAbsGeom hmask hmag pairFn cFn Eerr hEerr_nn happrox
      pairs hpairs_len hpairs_ok PsiVal psiPairs hpsi_len hpsi_ok
      hmain herr
      (EBox.map (fun z : CBox => iboxMid z.re)) (EBox.map (fun z : CBox => iboxRad z.re))
      (EBox.map (fun z : CBox => iboxMid z.im)) (EBox.map (fun z : CBox => iboxRad z.im))
      hlen1 hlen2 hlen3 hlen4
      hE2.1 hE2.2)

private lemma mem_evalHankelReMR_core {a b rc W L m : ℕ} (hab : a ≤ b) (_hW : 0 < W) (hb : b ≤ 98264)
    (_hL : 1 ≤ L)
    {maskVal : ℝ} {maskBox : IBox} (hmask : maskBox.mem maskVal)
    {pairFn : Fin 11 → Fin 11 → ℕ → ℝ} (_hpairSym : ∀ s₁ s₂ r, pairFn s₂ s₁ r = pairFn s₁ s₂ r)
    {cFn : Fin 11 → Fin 11 → ℕ → ℝ} (hcSym : ∀ s₁ s₂ d, cFn s₂ s₁ d = cFn s₁ s₂ d)
    {Eerr : Fin 11 → Fin 11 → ℝ} (hEsym : ∀ s₁ s₂, Eerr s₂ s₁ = Eerr s₁ s₂)
    (hEerr_nn : ∀ s₁ s₂, 0 ≤ Eerr s₁ s₂)
    (happrox : ∀ s₁ s₂, ∀ r ∈ Finset.Ico a b,
      |pairFn s₁ s₂ r - ∑ d ∈ Finset.range (2 * L - 1), cFn s₁ s₂ d * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d| ≤
        Eerr s₁ s₂)
    {pairs : List PairConvPre} (hpairs_len : pairs.length = upperPairs11.length)
    (hpairs_ok : ∀ k (hk : k < upperPairs11.length),
      let pr := pairs[k]'(by omega)
      let idx := upperPairs11[k]'hk
      pr.cM.length = 2 * L - 1 ∧ pr.cR.length = 2 * L - 1 ∧
      pr.sumCR = pr.cR.sum ∧
      pr.sumCM = (List.zipWith (fun a ar => intAbsFast a + ar) pr.cM pr.cR).sum ∧
      (∀ d < 2 * L - 1, |cFn idx.1 idx.2 d - (pr.cM.getD d 0 : ℝ) / (iScale : ℝ)| ≤ (pr.cR.getD d 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ pr.cR.getD d 0) ∧
      Eerr idx.1 idx.2 ≤ (pr.e12 : ℝ) / (iScale : ℝ))
    {PsiVal : Fin 11 → Fin 11 → ℂ} {psiMat : List (List CBox)}
    (hPsi : ∀ s₁ s₂, (psiMatLookup psiMat s₁ s₂).mem (PsiVal s₁ s₂))
    {EBox : List CBox} (hE_len : EBox.length = 2 * L - 1)
    (hE : ∀ d < 2 * L - 1, (EBox.getD d (CBox.ofIBox (IBox.ofInt 0))).mem
      (∑ r ∈ Finset.Ico a b, (((((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d : ℝ) : ℂ) *
        (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ))))) :
    (evalHankelReMR maskBox ((IBox.mk 0 maskBox.absHi).mulFast (geomSumPosBox a b))
      pairs (mkPsiPairs66 psiMat) EBox).mem
      (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
        (∑ r ∈ Finset.Ico a b, ((maskVal * pairFn s₁ s₂ r : ℝ) : ℂ) *
          (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((m * r : ℕ) : ℤ)))) *
        PsiVal s₁ s₂).re := by
  have hmask_nn : (0 : ℤ) ≤ maskBox.absHi := by
    have h1 := (abs_nonneg maskVal).trans (IBox.abs_le_absHi hmask)
    rw [le_div_iff₀ iScale_pos, zero_mul] at h1; exact_mod_cast h1
  have hmag := IBox.mem_mulFast (mr_mem_mk_zero_hi hmask_nn) (mem_geomSumPosBox hab hb)
  exact mem_evalHankelReMR_of_psiPairs hmask hmag hcSym hEsym hEerr_nn happrox
    hpairs_len hpairs_ok (by unfold mkPsiPairs66; exact List.length_map ..) (mr_hpsi_of_hPsi hPsi)
    hE_len hE

structure BlockPrecompMR where
  W : ℕ
  L : ℕ
  Nt : ℕ
  rc : ℕ
  maskBox : IBox
  maskAbsGeom : IBox
  r2 : IBox2
  uRe : IBox
  expRcBa : IBox
  smM : List ℤ
  smR : List ℤ
  pairs : List PairConvPre

def mkBlockPrecompMR (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (rData : List (List IBox × ℤ × ℤ)) : BlockPrecompMR :=
  let sps := shiftedPowSumsFast a b rc P
  let uRe := IBox.ofRat (7 * (W : ℤ)) 20000
  let r2 := expSplit2Fast (7 * (rc : ℤ)) 20000
  let expRcBa := (toIBox2 r2).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ))
  let scaledMoms := (List.range (2 * L + Nt)).map (fun k => IBox.ofRat (sps.getD k 0) ((W : ℤ) ^ k))
  let smM := scaledMoms.map iboxMid
  let smR := scaledMoms.map iboxRad
  let pList := rData.map Prod.fst
  let eList := rData.map (fun x => x.2.1)
  let kMaxList := (List.finRange 11).map (fun s => ((pList.getD s.1 []).map IBox.absHi).sum + eList.getD s.1 0)
  let pairs := upperPairs11.map (fun pr =>
    let conv := polyConvIBox (pList.getD pr.1.1 []) (pList.getD pr.2.1 []) L
    let e12 := (((IBox.mk 0 (eList.getD pr.1.1 0)).mulFast (IBox.mk 0 (kMaxList.getD pr.2.1 0))).add
      ((IBox.mk 0 (kMaxList.getD pr.1.1 0)).mulFast (IBox.mk 0 (eList.getD pr.2.1 0)))).hi
    let cM := conv.map iboxMid
    let cR := conv.map iboxRad
    { cM := cM, cR := cR, sumCR := cR.sum, sumCM := (List.zipWith (fun a ar => intAbsFast a + ar) cM cR).sum, e12 := e12 })
  { W := W, L := L, Nt := Nt, rc := rc, maskBox := maskBox,
    maskAbsGeom := (IBox.mk 0 maskBox.absHi).mulFast (geomSumPosBox a b),
    r2 := r2, uRe := uRe, expRcBa := expRcBa, smM := smM, smR := smR, pairs := pairs }

def mkDiffBlockPrecompMR (a b rc W L Nt P : ℕ) (maskBox : IBox)
    (rDataA rDataB : List (List IBox × ℤ × ℤ)) : BlockPrecompMR :=
  let sps := shiftedPowSumsFast a b rc P
  let uRe := IBox.ofRat (7 * (W : ℤ)) 20000
  let r2 := expSplit2Fast (7 * (rc : ℤ)) 20000
  let expRcBa := (toIBox2 r2).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ))
  let scaledMoms := (List.range (2 * L + Nt)).map (fun k => IBox.ofRat (sps.getD k 0) ((W : ℤ) ^ k))
  let smM := scaledMoms.map iboxMid
  let smR := scaledMoms.map iboxRad
  let pAList := rDataA.map Prod.fst
  let eAList := rDataA.map (fun x => x.2.1)
  let kMaxAList := (List.finRange 11).map (fun s => ((pAList.getD s.1 []).map IBox.absHi).sum + eAList.getD s.1 0)
  let pBList := rDataB.map Prod.fst
  let eBList := rDataB.map (fun x => x.2.1)
  let kMaxBList := (List.finRange 11).map (fun s => ((pBList.getD s.1 []).map IBox.absHi).sum + eBList.getD s.1 0)
  let pairs := upperPairs11.map (fun pr =>
    let convA := polyConvIBox (pAList.getD pr.1.1 []) (pAList.getD pr.2.1 []) L
    let convB := polyConvIBox (pBList.getD pr.1.1 []) (pBList.getD pr.2.1 []) L
    let conv := List.zipWith (fun x y => x.add y.neg) convA convB
    let e12A := (((IBox.mk 0 (eAList.getD pr.1.1 0)).mulFast (IBox.mk 0 (kMaxAList.getD pr.2.1 0))).add
      ((IBox.mk 0 (kMaxAList.getD pr.1.1 0)).mulFast (IBox.mk 0 (eAList.getD pr.2.1 0)))).hi
    let e12B := (((IBox.mk 0 (eBList.getD pr.1.1 0)).mulFast (IBox.mk 0 (kMaxBList.getD pr.2.1 0))).add
      ((IBox.mk 0 (kMaxBList.getD pr.1.1 0)).mulFast (IBox.mk 0 (eBList.getD pr.2.1 0)))).hi
    let cM := conv.map iboxMid
    let cR := conv.map iboxRad
    { cM := cM, cR := cR, sumCR := cR.sum, sumCM := (List.zipWith (fun a ar => intAbsFast a + ar) cM cR).sum, e12 := e12A + e12B })
  { W := W, L := L, Nt := Nt, rc := rc, maskBox := maskBox,
    maskAbsGeom := (IBox.mk 0 maskBox.absHi).mulFast (geomSumPosBox a b),
    r2 := r2, uRe := uRe, expRcBa := expRcBa, smM := smM, smR := smR, pairs := pairs }

def evalOneBlockAtFreqMR (b : BlockPrecompMR) (m : ℕ) (psiPairs : List PsiPairPre) : IBox :=
  let EBox := evalRBlockPowListBoxMR b.W b.L b.Nt m b.rc b.r2 b.uRe b.expRcBa b.smM b.smR
  let term := evalHankelReMR b.maskBox b.maskAbsGeom b.pairs psiPairs EBox
  if m == 0 then term else term.add term

def evalBlockWithPreMR (pre : BlockPrecompMR) (ms : List (ℕ × List CBox)) : IBox :=
  match pre with
  | ⟨W, L, Nt, rc, maskBox, maskAbsGeom, r2, uRe, expRcBa, smM, smR, pairs⟩ =>
    ms.foldl (fun acc pair =>
      let EBox := evalRBlockPowListBoxMR W L Nt pair.1 rc r2 uRe expRcBa smM smR
      let term := evalHankelReMR maskBox maskAbsGeom pairs (evalPsiPairs66Fast pair.2) EBox
      acc.add (if pair.1 == 0 then term else term.add term)) (IBox.ofInt 0)

lemma evalBlockWithPreMR_eq (pre : BlockPrecompMR) (ms : List (ℕ × List CBox)) :
    evalBlockWithPreMR pre ms =
    ms.foldl (fun acc pair =>
      acc.add (evalOneBlockAtFreqMR pre pair.1 (evalPsiPairs66Fast pair.2))) (IBox.ofInt 0) := by
  cases pre; rfl

private lemma foldl_add_ibox_shift {α : Type} (xs : List α) (f : α → IBox) (init : IBox) :
    xs.foldl (fun acc x => acc.add (f x)) init =
    init.add (xs.foldl (fun acc x => acc.add (f x)) (IBox.ofInt 0)) := by
  induction xs generalizing init with
  | nil => cases init; simp [IBox.add, IBox.ofInt]
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih, ih ((IBox.ofInt 0).add (f x))]
      cases init; cases f x; cases xs.foldl (fun acc x => acc.add (f x)) (IBox.ofInt 0)
      simp [IBox.add, IBox.ofInt, add_assoc]

lemma evalBlockWithPreMR_append (pre : BlockPrecompMR) (ms₁ ms₂ : List (ℕ × List CBox)) :
    evalBlockWithPreMR pre (ms₁ ++ ms₂) =
    (evalBlockWithPreMR pre ms₁).add (evalBlockWithPreMR pre ms₂) := by
  cases pre
  unfold evalBlockWithPreMR
  dsimp only
  rw [List.foldl_append]
  exact foldl_add_ibox_shift ms₂ _ _

lemma evalBlockWithPreMR_lo_ge_4 (pre : BlockPrecompMR)
    (ms c0 c1 c2 c3 : List (ℕ × List CBox))
    (hsplit : ms = c0 ++ c1 ++ c2 ++ c3)
    (l0 l1 l2 l3 target : ℤ)
    (h0 : decide (l0 ≤ (evalBlockWithPreMR pre c0).lo) = true)
    (h1 : decide (l1 ≤ (evalBlockWithPreMR pre c1).lo) = true)
    (h2 : decide (l2 ≤ (evalBlockWithPreMR pre c2).lo) = true)
    (h3 : decide (l3 ≤ (evalBlockWithPreMR pre c3).lo) = true)
    (hsum : decide (target ≤ l0 + l1 + l2 + l3) = true) :
    target ≤ (evalBlockWithPreMR pre ms).lo := by
  rw [hsplit]
  simp only [decide_eq_true_eq] at h0 h1 h2 h3 hsum
  simp only [evalBlockWithPreMR_append, IBox.add]
  omega

def evalBlocksByFreqMR (blks : List BlockPrecompMR) (ms : List (ℕ × List CBox)) : List IBox :=
  ms.foldl (fun accs pair =>
    let m := pair.1
    let psiPairs := evalPsiPairs66Fast pair.2
    List.zipWith (fun acc b => acc.add (evalOneBlockAtFreqMR b m psiPairs)) accs blks)
    (List.replicate blks.length (IBox.ofInt 0))

private lemma evalBlocksByFreqMR_aux (blks : List BlockPrecompMR)
    (ms : List (ℕ × List CBox)) (accs : List IBox) (hacc : accs.length = blks.length)
    (k : ℕ) (hk : k < blks.length) :
    (ms.foldl (fun accs pair =>
      let m := pair.1
      let psiPairs := evalPsiPairs66Fast pair.2
      List.zipWith (fun acc b => acc.add (evalOneBlockAtFreqMR b m psiPairs)) accs blks) accs).getD k (IBox.ofInt 0) =
    ms.foldl (fun acc pair =>
      let m := pair.1
      let psiPairs := evalPsiPairs66Fast pair.2
      acc.add (evalOneBlockAtFreqMR (blks[k]'hk) m psiPairs)) (accs.getD k (IBox.ofInt 0)) := by
  induction ms generalizing accs with
  | nil => rfl
  | cons pair rest ih =>
      simp only [List.foldl_cons]
      have hlen : (List.zipWith (fun acc b => acc.add (evalOneBlockAtFreqMR b pair.1 (evalPsiPairs66Fast pair.2))) accs blks).length = blks.length := by
        simp [List.length_zipWith, hacc]
      rw [ih _ hlen]
      congr 1
      have hk1 : k < accs.length := by omega
      have hk2 : k < (List.zipWith (fun acc b => acc.add (evalOneBlockAtFreqMR b pair.1 (evalPsiPairs66Fast pair.2))) accs blks).length := by omega
      rw [List.getD_eq_getElem _ _ hk2, List.getElem_zipWith, List.getD_eq_getElem _ _ hk1]

lemma evalBlocksByFreqMR_len (blks : List BlockPrecompMR) (ms : List (ℕ × List CBox)) :
    (evalBlocksByFreqMR blks ms).length = blks.length := by
  unfold evalBlocksByFreqMR
  have haux : ∀ (xs : List (ℕ × List CBox)) (accs : List IBox),
      accs.length = blks.length →
      (xs.foldl (fun accs pair =>
        let m := pair.1
        let psiPairs := evalPsiPairs66Fast pair.2
        List.zipWith (fun acc b => acc.add (evalOneBlockAtFreqMR b m psiPairs)) accs blks) accs).length = blks.length := by
    intro xs
    induction xs with
    | nil => intro accs h; exact h
    | cons pair rest ih =>
        intro accs h
        simp only [List.foldl_cons]
        exact ih _ (by simp [List.length_zipWith, h])
  exact haux ms _ (by simp)

lemma evalBlocksByFreqMR_getD (blks : List BlockPrecompMR) (ms : List (ℕ × List CBox))
    (k : ℕ) (hk : k < blks.length) :
    (evalBlocksByFreqMR blks ms).getD k (IBox.ofInt 0) =
    ms.foldl (fun acc pair =>
      acc.add (evalOneBlockAtFreqMR (blks[k]'hk) pair.1 (evalPsiPairs66Fast pair.2))) (IBox.ofInt 0) := by
  unfold evalBlocksByFreqMR
  rw [evalBlocksByFreqMR_aux blks ms _ (by simp) k hk]
  simp [hk]

set_option profiler true in
set_option diagnostics true in
theorem mem_evalBlockMChunk10MR {a b rc W L Nt P N_tr : ℕ}
    (hab : a ≤ b) (hW : 0 < W) (hb : b ≤ 98264) (hW_le : W ≤ 1400) (hL : 1 ≤ L)
    (hP : 2 * L + Nt ≤ P + 1)
    (hdist : ∀ r ∈ Finset.Ico a b, |(r : ℝ) - (rc : ℝ)| ≤ (W : ℝ))
    {f : ℕ → ℝ} {maskVal : ℝ} {maskBox : IBox} (hmask : maskBox.mem maskVal)
    {K : Fin 11 → ℕ → ℝ} {rData : List (List IBox × ℤ × ℤ)}
    {pBox : Fin 11 → List IBox} {p : Fin 11 → List ℝ} {err : Fin 11 → ℤ} {kMax : Fin 11 → ℤ}
    (hrlen : rData.length = 11)
    (hrget : ∀ s : Fin 11, rData.getD s.1 ([], 0, 0) = (pBox s, err s, kMax s))
    (hlen : ∀ s, (pBox s).length = L) (hp : ∀ s, PolyMem (pBox s) (p s))
    (herr_nn : ∀ s, 0 ≤ err s)
    (happrox : ∀ s, ∀ r ∈ Finset.Ico a b,
      |K s r - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (err s : ℝ) / (iScale : ℝ))
    (ms : List (ℕ × List CBox))
    (hms : ∀ pair ∈ ms, pair.1 < 112 ∧ ∀ e < 13,
      (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
        (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
          (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) :
    (ms.foldl (fun acc pair =>
      acc.add (evalOneBlockAtFreqMR (mkBlockPrecompMR a b rc W L Nt P maskBox rData) pair.1
        (evalPsiPairs66Fast pair.2))) (IBox.ofInt 0)).mem
      ((ms.map (fun pair =>
        (if pair.1 = 0 then (1 : ℝ) else 2) *
        (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, (((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
  have hpList : ∀ s : Fin 11, (rData.map Prod.fst).getD s.1 [] = pBox s := fun s => by
    have hs : s.1 < rData.length := by have := s.2; omega
    have h1 := congrArg Prod.fst (hrget s)
    rw [List.getD_eq_getElem _ _ (by simp [hs]), List.getElem_map]
    rw [List.getD_eq_getElem _ _ hs] at h1; exact h1
  have heList : ∀ s : Fin 11, (rData.map (fun x => x.2.1)).getD s.1 0 = err s := fun s => by
    have hs : s.1 < rData.length := by have := s.2; omega
    have h1 := congrArg (fun x : List IBox × ℤ × ℤ => x.2.1) (hrget s)
    rw [List.getD_eq_getElem _ _ (by simp [hs]), List.getElem_map]
    rw [List.getD_eq_getElem _ _ hs] at h1; exact h1
  set kMaxZ : Fin 11 → ℤ := fun s => ((pBox s).map IBox.absHi).sum + err s
  have hkMax_nn : ∀ s, 0 ≤ kMaxZ s := fun s => by
    have h1 := (abs_nonneg (evalPoly (p s) 0)).trans (mr_evalPoly_abs_le_absHi_sum (hp s) (by simp))
    rw [le_div_iff₀ iScale_pos, zero_mul] at h1
    have h1z : (0 : ℤ) ≤ ((pBox s).map IBox.absHi).sum := by exact_mod_cast h1
    dsimp [kMaxZ]; linarith [herr_nn s]
  have hkMax_list : ∀ s : Fin 11,
      ((List.finRange 11).map (fun t => (((rData.map Prod.fst).getD t.1 []).map IBox.absHi).sum +
        (rData.map (fun x => x.2.1)).getD t.1 0)).getD s.1 0 = kMaxZ s := fun s => by
    rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_finRange]
    simp only [hpList, heList]; rfl
  have hK_le : ∀ s, ∀ r ∈ Finset.Ico a b, |K s r| ≤ (kMaxZ s : ℝ) / (iScale : ℝ) := by
    intro s r hr
    have hu : |((r : ℝ) - (rc : ℝ)) / (W : ℝ)| ≤ 1 := by
      rw [abs_div, show |(W : ℝ)| = (W : ℝ) from abs_of_pos (Nat.cast_pos.mpr hW), div_le_one (Nat.cast_pos.mpr hW)]
      exact hdist r hr
    have h1 := mr_evalPoly_abs_le_absHi_sum (hp s) hu
    have h2 := happrox s r hr
    have htri : |K s r| ≤ |evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| +
        |K s r - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| := by
      calc |K s r| = |evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) +
              (K s r - evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ)))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have heq : (kMaxZ s : ℝ) / (iScale : ℝ) = (((pBox s).map IBox.absHi).sum : ℝ) / (iScale : ℝ) + (err s : ℝ) / (iScale : ℝ) := by
      dsimp [kMaxZ]; push_cast; rw [add_div]
    linarith
  have hp_le : ∀ s, ∀ r ∈ Finset.Ico a b, |evalPoly (p s) (((r : ℝ) - (rc : ℝ)) / (W : ℝ))| ≤ (kMaxZ s : ℝ) / (iScale : ℝ) := by
    intro s r hr
    have hu : |((r : ℝ) - (rc : ℝ)) / (W : ℝ)| ≤ 1 := by
      rw [abs_div, show |(W : ℝ)| = (W : ℝ) from abs_of_pos (Nat.cast_pos.mpr hW), div_le_one (Nat.cast_pos.mpr hW)]
      exact hdist r hr
    have h1 := mr_evalPoly_abs_le_absHi_sum (hp s) hu
    have heq : (kMaxZ s : ℝ) / (iScale : ℝ) = (((pBox s).map IBox.absHi).sum : ℝ) / (iScale : ℝ) + (err s : ℝ) / (iScale : ℝ) := by
      dsimp [kMaxZ]; push_cast; rw [add_div]
    have h2 : (0 : ℝ) ≤ (err s : ℝ) / (iScale : ℝ) := div_nonneg (by exact_mod_cast herr_nn s) iScale_pos.le
    linarith
  set cFn : Fin 11 → Fin 11 → ℕ → ℝ := fun s₁ s₂ d =>
    ∑ k₁ ∈ Finset.range L, if k₁ ≤ d ∧ d - k₁ < L then (p s₁).getD k₁ 0 * (p s₂).getD (d - k₁) 0 else 0
  have hcSym : ∀ s₁ s₂ d, cFn s₂ s₁ d = cFn s₁ s₂ d := by
    intro s₁ s₂ d
    dsimp [cFn]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k₁ _ => d - k₁) ?_ ?_ ?_ ?_
    · intro k₁ hk₁; simp only [Finset.mem_filter, Finset.mem_range] at hk₁ ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ heq; simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂; omega
    · intro k₂ hk₂; simp only [Finset.mem_filter, Finset.mem_range] at hk₂
      refine ⟨d - k₂, ?_, by omega⟩; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro k₁ hk₁; simp only [Finset.mem_filter, Finset.mem_range] at hk₁
      have hsub : d - (d - k₁) = k₁ := by omega
      rw [hsub, mul_comm]
  set Eerr : Fin 11 → Fin 11 → ℝ := fun s₁ s₂ =>
    ((err s₁ : ℝ) / (iScale : ℝ)) * ((kMaxZ s₂ : ℝ) / (iScale : ℝ)) +
    ((kMaxZ s₁ : ℝ) / (iScale : ℝ)) * ((err s₂ : ℝ) / (iScale : ℝ))
  have hEsym : ∀ s₁ s₂, Eerr s₂ s₁ = Eerr s₁ s₂ := fun s₁ s₂ => by dsimp [Eerr]; ring
  have hEerr_nn : ∀ s₁ s₂, 0 ≤ Eerr s₁ s₂ := fun s₁ s₂ => by
    dsimp [Eerr]
    exact add_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast herr_nn s₁) iScale_pos.le) (div_nonneg (by exact_mod_cast hkMax_nn s₂) iScale_pos.le))
      (mul_nonneg (div_nonneg (by exact_mod_cast hkMax_nn s₁) iScale_pos.le) (div_nonneg (by exact_mod_cast herr_nn s₂) iScale_pos.le))
  have hpair_approx : ∀ s₁ s₂, ∀ r ∈ Finset.Ico a b,
      |K s₁ r * K s₂ r - ∑ d ∈ Finset.range (2 * L - 1), cFn s₁ s₂ d * (((r : ℝ) - (rc : ℝ)) / (W : ℝ)) ^ d| ≤
        Eerr s₁ s₂ := by
    intro s₁ s₂ r hr
    have hmul := evalPoly_mul_eq_sum_conv (p s₁) (p s₂) L (by rw [← (hp s₁).length_eq, hlen s₁])
      (by rw [← (hp s₂).length_eq, hlen s₂]) hL (((r : ℝ) - (rc : ℝ)) / (W : ℝ))
    rw [← hmul]
    set u := ((r : ℝ) - (rc : ℝ)) / (W : ℝ)
    have hdecomp : K s₁ r * K s₂ r - evalPoly (p s₁) u * evalPoly (p s₂) u =
        (K s₁ r - evalPoly (p s₁) u) * K s₂ r + evalPoly (p s₁) u * (K s₂ r - evalPoly (p s₂) u) := by ring
    rw [hdecomp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add
      (mul_le_mul (happrox s₁ r hr) (hK_le s₂ r hr) (abs_nonneg _) (div_nonneg (by exact_mod_cast herr_nn s₁) iScale_pos.le))
      (mul_le_mul (hp_le s₁ r hr) (happrox s₂ r hr) (abs_nonneg _) (div_nonneg (by exact_mod_cast hkMax_nn s₁) iScale_pos.le))
  set pre := mkBlockPrecompMR a b rc W L Nt P maskBox rData
  have hpairs_ok : ∀ k (hk : k < upperPairs11.length),
      let pr := pre.pairs[k]'(by dsimp [pre, mkBlockPrecompMR]; rw [List.length_map]; exact hk)
      let idx := upperPairs11[k]'hk
      pr.cM.length = 2 * L - 1 ∧ pr.cR.length = 2 * L - 1 ∧
      pr.sumCR = pr.cR.sum ∧
      pr.sumCM = (List.zipWith (fun a ar => intAbsFast a + ar) pr.cM pr.cR).sum ∧
      (∀ d < 2 * L - 1, |cFn idx.1 idx.2 d - (pr.cM.getD d 0 : ℝ) / (iScale : ℝ)| ≤ (pr.cR.getD d 0 : ℝ) / (iScale : ℝ) ∧ 0 ≤ pr.cR.getD d 0) ∧
      Eerr idx.1 idx.2 ≤ (pr.e12 : ℝ) / (iScale : ℝ) := by
    intro k hk
    set idx := upperPairs11[k]'hk
    have hpr_eq : pre.pairs[k]'(by dsimp [pre, mkBlockPrecompMR]; rw [List.length_map]; exact hk) =
        let conv := polyConvIBox (pBox idx.1) (pBox idx.2) L
        let e12 := (((IBox.mk 0 (err idx.1)).mulFast (IBox.mk 0 (kMaxZ idx.2))).add
          ((IBox.mk 0 (kMaxZ idx.1)).mulFast (IBox.mk 0 (err idx.2)))).hi
        let cM := conv.map iboxMid
        let cR := conv.map iboxRad
        { cM := cM, cR := cR, sumCR := cR.sum, sumCM := (List.zipWith (fun a ar => intAbsFast a + ar) cM cR).sum, e12 := e12 } := by
      dsimp only [pre, mkBlockPrecompMR]
      rw [List.getElem_map]
      simp only [hkMax_list]
      simp only [hpList, heList]
      rfl
    rw [hpr_eq]
    refine ⟨by simp [polyConvIBox_len], by simp [polyConvIBox_len], rfl, rfl, ?_, ?_⟩
    · intro d hd
      have hc := mem_polyConvIBox (hlen idx.1) (hlen idx.2) (hp idx.1) (hp idx.2) d hd
      rw [List.getD_eq_getElem _ _ (by simp [polyConvIBox_len, hd]),
          List.getD_eq_getElem _ _ (by simp [polyConvIBox_len, hd]),
          List.getElem_map, List.getElem_map]
      rw [List.getD_eq_getElem _ _ (by simp [polyConvIBox_len, hd])] at hc
      exact iboxMid_rad_bounds hc
    · have hm := IBox.mem_add
        (IBox.mem_mulFast (mr_mem_mk_zero_hi (herr_nn idx.1)) (mr_mem_mk_zero_hi (hkMax_nn idx.2)))
        (IBox.mem_mulFast (mr_mem_mk_zero_hi (hkMax_nn idx.1)) (mr_mem_mk_zero_hi (herr_nn idx.2)))
      exact hm.2
  have hfold : ∀ (l : List (ℕ × List CBox)) (init : IBox) (x0 : ℝ),
      (∀ pair ∈ l, pair.1 < 112 ∧ ∀ e < 13,
        (pair.2.getD e (CBox.ofIBox (IBox.ofInt 0))).mem
          (((10 : ℝ) ^ e : ℂ) * shellGenPolyN N_tr (fun j => 8 * f j) e
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))) →
      init.mem x0 →
      (l.foldl (fun acc pair =>
        acc.add (evalOneBlockAtFreqMR pre pair.1 (evalPsiPairs66Fast pair.2))) init).mem
        (x0 + (l.map (fun pair =>
          (if pair.1 = 0 then (1 : ℝ) else 2) *
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Ico a b, (((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
              (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ))))) *
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re)).sum) := by
    intro l
    induction l with
    | nil => intro init x0 _ hinit; simpa using hinit
    | cons pair tl ih =>
      intro init x0 hl hinit
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hp_mem := hl pair (List.mem_cons_self ..)
      have hE := mem_evalRBlockPowListBoxMR hab hW hW_le hp_mem.1 hdist hP
      have hmask_nn : (0 : ℤ) ≤ maskBox.absHi := by
        have h1 := (abs_nonneg maskVal).trans (IBox.abs_le_absHi hmask)
        rw [le_div_iff₀ iScale_pos, zero_mul] at h1; exact_mod_cast h1
      have hmag := IBox.mem_mulFast (mr_mem_mk_zero_hi hmask_nn) (mem_geomSumPosBox hab hb)
      have hterm : (evalHankelReMR maskBox ((IBox.mk 0 maskBox.absHi).mulFast (geomSumPosBox a b)) pre.pairs
          (evalPsiPairs66Fast pair.2)
          (evalRBlockPowListBoxMR W L Nt pair.1 rc (expSplit2Fast (7 * (rc : ℤ)) 20000)
            (IBox.ofRat (7 * (W : ℤ)) 20000)
            ((toIBox2 (expSplit2Fast (7 * (rc : ℤ)) 20000)).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ)))
            (((List.range (2 * L + Nt)).map (fun k => IBox.ofRat ((shiftedPowSumsFast a b rc P).getD k 0) ((W : ℤ) ^ k))).map iboxMid)
            (((List.range (2 * L + Nt)).map (fun k => IBox.ofRat ((shiftedPowSumsFast a b rc P).getD k 0) ((W : ℤ) ^ k))).map iboxRad))).mem
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
            (∑ r ∈ Finset.Ico a b, ((maskVal * (K s₁ r * K s₂ r) : ℝ) : ℂ) *
              (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ)))) *
            (((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re := by
        generalize hpsi_eq : evalPsiPairs66Fast pair.2 = psiPairs
        have hPsiVal_aux : ∀ (PsiVal : Fin 11 → Fin 11 → ℂ),
            (∀ s₁ s₂, PsiVal s₁ s₂ = ((pairTuples39 s₁ s₂).map (fun q =>
              (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
                (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum) →
            (evalHankelReMR maskBox ((IBox.mk 0 maskBox.absHi).mulFast (geomSumPosBox a b)) pre.pairs
              psiPairs
              (evalRBlockPowListBoxMR W L Nt pair.1 rc (expSplit2Fast (7 * (rc : ℤ)) 20000)
                (IBox.ofRat (7 * (W : ℤ)) 20000)
                ((toIBox2 (expSplit2Fast (7 * (rc : ℤ)) 20000)).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ)))
                (((List.range (2 * L + Nt)).map (fun k => IBox.ofRat ((shiftedPowSumsFast a b rc P).getD k 0) ((W : ℤ) ^ k))).map iboxMid)
                (((List.range (2 * L + Nt)).map (fun k => IBox.ofRat ((shiftedPowSumsFast a b rc P).getD k 0) ((W : ℤ) ^ k))).map iboxRad))).mem
              (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
                (∑ r ∈ Finset.Ico a b, ((maskVal * (K s₁ r * K s₂ r) : ℝ) : ℂ) *
                  (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ)))) *
                PsiVal s₁ s₂).re := by
          intro PsiVal hPsiVal
          exact mem_evalHankelReMR_of_psiPairs hmask hmag
            (pairFn := fun s₁ s₂ r => K s₁ r * K s₂ r) (PsiVal := PsiVal)
            hcSym hEsym hEerr_nn hpair_approx (by dsimp [pre, mkBlockPrecompMR]; exact List.length_map ..) hpairs_ok
            (by rw [← hpsi_eq]; exact evalPsiPairs66Fast_len pair.2)
            (mem_evalPsiPairs66Fast hp_mem.2 hPsiVal hpsi_eq.symm)
            (evalRBlockPowListBoxMR_len ..) hE
        exact hPsiVal_aux (fun s₁ s₂ => ((pairTuples39 s₁ s₂).map (fun q =>
          (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
            (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum) (fun _ _ => rfl)
      have hterm_eq : (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, ((maskVal * (K s₁ r * K s₂ r) : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ)))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re =
          (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, ((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ)))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re := by
        refine congrArg Complex.re (Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_)
        congr 1; refine Finset.sum_congr rfl fun r _ => by congr 1; exact congrArg Complex.ofReal (by ring)
      rw [hterm_eq] at hterm
      set termVal : ℝ := (∑ s₁ : Fin 11, ∑ s₂ : Fin 11,
          (∑ r ∈ Finset.Ico a b, ((maskVal * K s₁ r * K s₂ r : ℝ) : ℂ) *
            (Complex.exp (((7 / 20000 : ℝ) : ℂ) * (r : ℂ)) * rootOfUnity jM ^ (-((pair.1 * r : ℕ) : ℤ)))) *
          (((pairTuples39 s₁ s₂).map (fun q =>
            (q.1 : ℂ) * blockGenPoly39 N_tr (fun j => 8 * f j) q.2
              (Complex.exp (-((7 / 20000 : ℝ) : ℂ)) * rootOfUnity jM ^ pair.1))).sum)).re
      have hbox_eq : evalHankelReMR pre.maskBox pre.maskAbsGeom pre.pairs (evalPsiPairs66Fast pair.2)
          (evalRBlockPowListBoxMR pre.W pre.L pre.Nt pair.1 pre.rc pre.r2 pre.uRe pre.expRcBa pre.smM pre.smR) =
          evalHankelReMR maskBox ((IBox.mk 0 maskBox.absHi).mulFast (geomSumPosBox a b)) pre.pairs
            (evalPsiPairs66Fast pair.2)
            (evalRBlockPowListBoxMR W L Nt pair.1 rc (expSplit2Fast (7 * (rc : ℤ)) 20000)
              (IBox.ofRat (7 * (W : ℤ)) 20000)
              ((toIBox2 (expSplit2Fast (7 * (rc : ℤ)) 20000)).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ)))
              (((List.range (2 * L + Nt)).map (fun k => IBox.ofRat ((shiftedPowSumsFast a b rc P).getD k 0) ((W : ℤ) ^ k))).map iboxMid)
              (((List.range (2 * L + Nt)).map (fun k => IBox.ofRat ((shiftedPowSumsFast a b rc P).getD k 0) ((W : ℤ) ^ k))).map iboxRad)) := by
        have h1 : pre.maskBox = maskBox := rfl
        have h2 : pre.maskAbsGeom = (IBox.mk 0 maskBox.absHi).mulFast (geomSumPosBox a b) := rfl
        have h3 : evalRBlockPowListBoxMR pre.W pre.L pre.Nt pair.1 pre.rc pre.r2 pre.uRe pre.expRcBa pre.smM pre.smR =
            evalRBlockPowListBoxMR W L Nt pair.1 rc (expSplit2Fast (7 * (rc : ℤ)) 20000)
              (IBox.ofRat (7 * (W : ℤ)) 20000)
              ((toIBox2 (expSplit2Fast (7 * (rc : ℤ)) 20000)).mulFast (IBox.ofInt ((b - a : ℕ) : ℤ)))
              (((List.range (2 * L + Nt)).map (fun k => IBox.ofRat ((shiftedPowSumsFast a b rc P).getD k 0) ((W : ℤ) ^ k))).map iboxMid)
              (((List.range (2 * L + Nt)).map (fun k => IBox.ofRat ((shiftedPowSumsFast a b rc P).getD k 0) ((W : ℤ) ^ k))).map iboxRad) := rfl
        rw [h1, h2, h3]
      have hone : (evalOneBlockAtFreqMR pre pair.1 (evalPsiPairs66Fast pair.2)).mem
          ((if pair.1 = 0 then (1 : ℝ) else 2) * termVal) := by
        unfold evalOneBlockAtFreqMR
        dsimp only
        rw [hbox_eq]
        by_cases h0 : pair.1 = 0
        · have hb0 : (pair.1 == 0) = true := beq_iff_eq.mpr h0
          rw [if_pos h0, hb0, if_pos rfl, one_mul]
          exact hterm
        · have hb0 : (pair.1 == 0) = false := beq_false_of_ne h0
          have h2 := IBox.mem_add hterm hterm
          rw [if_neg h0, hb0]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [two_mul]; exact h2
      have hadd := IBox.mem_add hinit hone
      have hrec := ih _ _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hadd
      simpa [add_assoc] using hrec
  have h := hfold ms (IBox.ofInt 0) 0 hms (by simpa using IBox.mem_ofInt 0)
  simpa only [zero_add] using h

end MidRadEngine

end PrimeGap186PhysicalIntegralBounds
