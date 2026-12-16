import re, glob
base = "Conjectures/TwinPrimes/PrimeGap186PhysicalIntegralBounds"
caps = ["35265", "35419", "44781", "44976", "46580", "49152", "68225"]
print("import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast")
for cap in caps:
    print(f"import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap{cap}PeA")
    print(f"import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCap{cap}PeB")
print("open PrimeGap186 PrimeGap186PhysicalIntegralBounds")
print("def maskBoxOf : Nat -> IBox | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box")
print("def split8 {α : Type} (xs : List α) : List (List α) := let n := (xs.length + 7) / 8; (List.range 8).map (fun i => (xs.drop (i * n)).take n)")
print("def runCap (name : String) (ms : List (Nat × List CBox)) (blks : List (Nat × Nat × Nat × Nat × Nat × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × Int)) : IO Unit := do")
print("  let chs := split8 ms")
print("  let mut idx := 0")
print("  for b in blks do")
print("    let (a, bb, rc, W, mid, sh0, sh1, sh2, lo) := b")
print("    let r012 := k012PolyBox sh0.1 sh0.2.1 sh0.2.2.1 sh0.2.2.2 sh1.1 sh1.2.1 sh1.2.2.1 sh1.2.2.2 sh2.1 sh2.2.1 sh2.2.2.1 sh2.2.2.2 a bb rc W 10")
print("    let los := chs.map (fun ch => (evalBlockMChunk10Fast a bb rc W 10 16 35 (maskBoxOf mid) r012.1 r012.2.1 ch).lo)")
print('    IO.println s!"CHUNK_BOUNDS {name} {idx} {lo} {los.foldl (· + ·) 0} {los}"')
print("    idx := idx + 1")
print("def main : IO Unit := do")
for cap in caps:
    src = ""
    for rf in sorted(glob.glob(f"{base}/TrialJCertCap{cap}RChk*.lean")):
        t = open(rf).read()
        m = re.search(rf"def cap{cap}RBlks_0 : List Cap{cap}RBlk := \[(.*?)\n\]", t, re.S)
        if m:
            src = m.group(1)
            break
    rows = re.findall(r"⟨([^⟩]+)⟩", src)
    assert len(rows) > 0, f"No rows for {cap}"
    tup_rows = ", ".join(f"({r})" for r in rows)
    print(f'  runCap "{cap}" (cap{cap}PeMainA ++ cap{cap}PeMainB) [{tup_rows}]')
