import re, glob

base = "Conjectures/TwinPrimes/PrimeGap186PhysicalIntegralBounds"
caps_b = ["35265", "35419", "44781", "44976"]
caps_a = ["46580", "49152", "68225"]
all_caps = caps_b + caps_a

print("import Conjectures.TwinPrimes.PrimeGap186PhysicalIntegralBounds.TrialJCertCapFast")
print("set_option maxHeartbeats 0")
print("open PrimeGap186 PrimeGap186PhysicalIntegralBounds")
print("def maskBoxOf : Nat -> IBox | 0 => maskOneBox | 1 => maskAlphaPlusBox | 2 => maskNegC2Box | 3 => maskC1Box | _ => maskC0Box")
print("def split8 {α : Type} (xs : List α) : List (List α) := let n := (xs.length + 7) / 8; (List.range 8).map (fun i => (xs.drop (i * n)).take n)")

for cap in all_caps:
    for suffix in ["PeA", "PeB"]:
        t = open(f"{base}/TrialJCertCap{cap}{suffix}.lean").read()
        m = re.search(rf"(private def cap{cap}PeMain{suffix[-1]}_0[\s\S]*?\ndef cap{cap}PeMain{suffix[-1]} : List \(ℕ × List CBox\) := [^\n]+)", t)
        assert m, f"Could not find PeMain data in TrialJCertCap{cap}{suffix}.lean"
        print(m.group(1))

print("""abbrev BlkB := Nat × Nat × Nat × Nat × Nat × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × Int
abbrev Blk49152 := Nat × Nat × Nat × Nat × Nat × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × Int
abbrev Blk68225 := Nat × Nat × Nat × Nat × Nat × (Nat × Nat × Nat × Nat) × Int

def parMap {α β : Type} (f : α → β) (xs : List α) : List β :=
  (xs.map (fun x => Task.spawn (prio := .dedicated) (fun _ => f x))).map Task.get

def sliceList {α : Type} (xs : List α) (s e : Nat) : List (Nat × α) :=
  ((xs.drop s).take (e - s)).zipIdx s |>.map (fun p => (p.2, p.1))

def runCapB (name : String) (ms : List (Nat × List CBox)) (blks : List BlkB) (s e : Nat) : IO Unit := do
  let chs := split8 ms
  for (idx, b) in sliceList blks s e do
    let (a, bb, rc, W, mid, sh0, sh1, sh2, lo) := b
    let r012 := k012PolyBox sh0.1 sh0.2.1 sh0.2.2.1 sh0.2.2.2 sh1.1 sh1.2.1 sh1.2.2.1 sh1.2.2.2 sh2.1 sh2.2.1 sh2.2.2.1 sh2.2.2.2 a bb rc W 10
    let los := parMap (fun ch => (evalBlockMChunk10Fast a bb rc W 10 16 35 (maskBoxOf mid) r012.1 r012.2.1 ch).lo) chs
    IO.println s!"CHUNK_BOUNDS {name} {idx} {lo} {los.foldl (· + ·) 0} {los}"
    (← IO.getStdout).flush

def runCap46580 (ms : List (Nat × List CBox)) (blks : List BlkB) (s e : Nat) : IO Unit := do
  let chs := split8 ms
  for (idx, b) in sliceList blks s e do
    let (a, bb, rc, W, mid, sh0, sh1, sh2, lo) := b
    let r01 := k01PolyBox sh0.1 sh0.2.1 sh0.2.2.1 sh0.2.2.2 sh1.1 sh1.2.1 sh1.2.2.1 sh1.2.2.2 a bb rc W 11
    let r012 := k012PolyBox sh0.1 sh0.2.1 sh0.2.2.1 sh0.2.2.2 sh1.1 sh1.2.1 sh1.2.2.1 sh1.2.2.2 sh2.1 sh2.2.1 sh2.2.2.1 sh2.2.2.2 a bb rc W 11
    let los := parMap (fun ch => (evalDiffBlockMChunk10Fast a bb rc W 11 20 41 (maskBoxOf mid) r012.1 r01.1 r012.2.1 r01.2.1 ch).lo) chs
    IO.println s!"CHUNK_BOUNDS 46580 {idx} {lo} {los.foldl (· + ·) 0} {los}"
    (← IO.getStdout).flush

def runCap49152 (ms : List (Nat × List CBox)) (blks : List Blk49152) (s e : Nat) : IO Unit := do
  let chs := split8 ms
  for (idx, b) in sliceList blks s e do
    let (a, bb, rc, W, mid, sh0, sh1, lo) := b
    let r0 := k0PolyBox sh0.1 sh0.2.1 sh0.2.2.1 sh0.2.2.2 a bb rc W 11
    let r01 := k01PolyBox sh0.1 sh0.2.1 sh0.2.2.1 sh0.2.2.2 sh1.1 sh1.2.1 sh1.2.2.1 sh1.2.2.2 a bb rc W 11
    let los := parMap (fun ch => (evalDiffBlockMChunk10Fast a bb rc W 11 20 41 (maskBoxOf mid) r01.1 r0.1 r01.2.1 r0.2.1 ch).lo) chs
    IO.println s!"CHUNK_BOUNDS 49152 {idx} {lo} {los.foldl (· + ·) 0} {los}"
    (← IO.getStdout).flush

def runCap68225 (ms : List (Nat × List CBox)) (blks : List Blk68225) (s e : Nat) : IO Unit := do
  let chs := split8 ms
  for (idx, b) in sliceList blks s e do
    let (a, bb, rc, W, mid, sh0, lo) := b
    let r0 := k0PolyBox sh0.1 sh0.2.1 sh0.2.2.1 sh0.2.2.2 a bb rc W 11
    let los := parMap (fun ch => (evalBlockMChunk10Fast a bb rc W 11 28 49 (maskBoxOf mid) r0.1 r0.2.1 ch).lo) chs
    IO.println s!"CHUNK_BOUNDS 68225 {idx} {lo} {los.foldl (· + ·) 0} {los}"
    (← IO.getStdout).flush
""")

def extract_rows(cap):
    rows = []
    for rf in sorted(glob.glob(f"{base}/TrialJCertCap{cap}RChk*.lean")):
        t = open(rf).read()
        for m in re.finditer(rf"def cap{cap}RBlks_\d+ : List Cap{cap}RBlk := \[(.*?)\n\]", t, re.S):
            rows.extend(re.findall(r"⟨([^⟩]+)⟩", m.group(1)))
    assert len(rows) > 0, f"No rows for {cap}"
    return ", ".join(f"({r})" for r in rows)

for cap in caps_b:
    print(f'def blks_{cap} : List BlkB := [{extract_rows(cap)}]')
print(f'def blks_46580 : List BlkB := [{extract_rows("46580")}]')
print(f'def blks_49152 : List Blk49152 := [{extract_rows("49152")}]')
print(f'def blks_68225 : List Blk68225 := [{extract_rows("68225")}]')

print("""def parseSpec (spec : String) (defaultLen : Nat) : String × Nat × Nat :=
  match spec.splitOn ":" with
  | [cap, s, e] => (cap, s.toNat!, e.toNat!)
  | [cap] => (cap, 0, defaultLen)
  | _ => (spec, 0, defaultLen)

def main (args : List String) : IO Unit := do
  let targets := if args.isEmpty then ["35265", "35419", "44781", "44976", "46580", "49152", "68225"] else args
  for spec in targets do
    let (cap, s, e) := parseSpec spec 1000
    match cap with
    | "35265" => runCapB "35265" (cap35265PeMainA ++ cap35265PeMainB) blks_35265 s e
    | "35419" => runCapB "35419" (cap35419PeMainA ++ cap35419PeMainB) blks_35419 s e
    | "44781" => runCapB "44781" (cap44781PeMainA ++ cap44781PeMainB) blks_44781 s e
    | "44976" => runCapB "44976" (cap44976PeMainA ++ cap44976PeMainB) blks_44976 s e
    | "46580" => runCap46580 (cap46580PeMainA ++ cap46580PeMainB) blks_46580 s e
    | "49152" => runCap49152 (cap49152PeMainA ++ cap49152PeMainB) blks_49152 s e
    | "68225" => runCap68225 (cap68225PeMainA ++ cap68225PeMainB) blks_68225 s e
    | _ => IO.eprintln s!"Unknown cap: {spec}"
""")
