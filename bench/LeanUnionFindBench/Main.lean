import LeanUnionFindBench.Workloads

/-! `lake exe bench [n] [rounds]` (defaults 10⁶ and 5). Each round runs every (implementation,
workload) pair once, interleaved. Prints the minimum ms per pair and checks that all checksums
agree. Pin to one core for stable numbers: `taskset -c 2 …`. -/

open LeanUnionFindBench

/-- Applies `f` to `x` when the action runs. `x` is passed, not captured in a closure, so it stays
unshared and can be updated in place. -/
@[noinline] def runNow (f : α → β) (x : α) : IO β := pure (f x)

/-- One workload on a fresh structure: (ns, checksum). Only the workload itself is timed. -/
@[specialize] def timeOnce [ops : Ops σ] (n : Nat) (w : σ → σ × Nat) : IO (Nat × Nat) := do
  let uf ← runNow ops.create n
  let t0 ← IO.monoNanosNow
  let (uf, c) ← runNow w uf
  let t1 ← IO.monoNanosNow
  return (t1 - t0, c * 1000003 + ops.numClasses uf)

/-- One implementation, each workload once. -/
@[specialize] def round [ops : Ops σ] (i : Input) : IO (Array (Nat × Nat)) :=
  [ w1 (ops := ops) i,
    w2 (ops := ops) i,
    w3 (ops := ops) i,
    w4 (ops := ops) i,
    w5 (ops := ops) i,
    w6 (ops := ops) i,
    w7 (ops := ops) i
  ].toArray.mapM
    (timeOnce (ops := ops) i.n)

def workloads := #["W1 random", "W2 unions", "W3 rank", "W4 10%", "W5 grid", "W6 skewed", "W7 cluster"]
def impls := #["batteries", "proto", "half", "split", "full", "bytes", "size"]

/-- All implementations, in the order of `impls`. -/
def roundAll (i : Input) : IO (Array (Array (Nat × Nat))) := do
  return #[
    ← round (ops := batteriesOps) i,
    ← round (ops := protoOps) i,
    ← round (ops := halfOps) i,
    ← round (ops := splitOps) i,
    ← round (ops := fullOps) i,
    ← round (ops := bytesOps) i,
    ← round (ops := sizeOps) i
  ]

def cell (s : String) : String := "".pushn ' ' (12 - s.length) ++ s

def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 1000000
  let rounds := (args[1]? >>= String.toNat?).getD 5
  let i := Input.gen n
  let mut best : Array (Array (Nat × Nat)) := (← roundAll i)  -- (min ns, checksum)
  for _ in [1:rounds] do
    let r ← roundAll i
    best := best.zipWith (·.zipWith (fun (t, c) (t', _) => (min t t', c)) ·) r
  IO.println s!"n = {n}, rounds = {rounds}, min ms"
  IO.println <| (cell "").append (String.join (workloads.toList.map cell))
  for (name, row) in impls.zip best do
    IO.println <| (cell name).append (String.join (row.toList.map (cell <| toString <| ·.1 / 1000000)))
  let ok := best.all (·.map (·.2) == best[0]!.map (·.2))
  IO.println (if ok then "checksums: all agree" else "checksums: MISMATCH")
  return if ok then 0 else 1
