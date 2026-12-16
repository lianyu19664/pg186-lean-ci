import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35419RChkA

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

private lemma cap35419RBlk_chk_4_a : cap35419BlkCheck (cap35419RBlks.getD 8 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_4_b : cap35419BlkCheck (cap35419RBlks.getD 9 cap35419RBlkDef) = true := by decide +kernel
lemma cap35419RBlk_chk_4 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (8 + j) cap35419RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35419RBlk_chk_4_a, cap35419RBlk_chk_4_b⟩
private lemma cap35419RBlk_chk_5_a : cap35419BlkCheck (cap35419RBlks.getD 10 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_5_b : cap35419BlkCheck (cap35419RBlks.getD 11 cap35419RBlkDef) = true := by decide +kernel
lemma cap35419RBlk_chk_5 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (10 + j) cap35419RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35419RBlk_chk_5_a, cap35419RBlk_chk_5_b⟩
private lemma cap35419RBlk_chk_6_a : cap35419BlkCheck (cap35419RBlks.getD 12 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_6_b : cap35419BlkCheck (cap35419RBlks.getD 13 cap35419RBlkDef) = true := by decide +kernel
lemma cap35419RBlk_chk_6 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (12 + j) cap35419RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35419RBlk_chk_6_a, cap35419RBlk_chk_6_b⟩
private lemma cap35419RBlk_chk_7_a : cap35419BlkCheck (cap35419RBlks.getD 14 cap35419RBlkDef) = true := by decide +kernel
private lemma cap35419RBlk_chk_7_b : cap35419BlkCheck (cap35419RBlks.getD 15 cap35419RBlkDef) = true := by decide +kernel
lemma cap35419RBlk_chk_7 : (List.range 2).all (fun j => cap35419BlkCheck (cap35419RBlks.getD (14 + j) cap35419RBlkDef)) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨cap35419RBlk_chk_7_a, cap35419RBlk_chk_7_b⟩

end PrimeGap186PhysicalIntegralBounds
