import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap35265RChkA

set_option Elab.async false

namespace PrimeGap186PhysicalIntegralBounds

open PrimeGap186 Complex

lemma cap35265RBlk_chk_4 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (8 + j) cap35265RBlkDef)) = true := by decide +kernel
lemma cap35265RBlk_chk_5 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (10 + j) cap35265RBlkDef)) = true := by decide +kernel
lemma cap35265RBlk_chk_6 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (12 + j) cap35265RBlkDef)) = true := by decide +kernel
lemma cap35265RBlk_chk_7 : (List.range 2).all (fun j => cap35265BlkCheck (cap35265RBlks.getD (14 + j) cap35265RBlkDef)) = true := by decide +kernel

end PrimeGap186PhysicalIntegralBounds
