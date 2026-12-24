import LeanUnionFindBench.Variants

/-! Inputs (generated before timing) and workloads W1–W7. A workload takes a fresh structure and
returns the final one with a count that depends only on the answers. -/

namespace LeanUnionFindBench

/-! ## Random inputs -/

abbrev Rng := StdGen

def Rng.ofSeed (seed : UInt64) : Rng := mkStdGen seed.toNat

/-- Uniform in `[0, n)`. -/
def Rng.below (g : Rng) (n : Nat) : Rng × Nat :=
  let (x, g) := randNat g 0 (n - 1); (g, x)

/-- Skewed in `[0, n)`: `r³/n²`, about half the draws in the lowest 1/8. -/
def Rng.skewed (g : Rng) (n : Nat) : Rng × Nat :=
  let (g, r) := g.below n; (g, r * r * r / (n * n))

/-- Two uniform values. -/
def Rng.pair (g : Rng) (n : Nat) : Rng × Nat × Nat :=
  let (g, x) := g.below n; let (g, y) := g.below n; (g, x, y)

def Rng.skewedPair (g : Rng) (n : Nat) : Rng × Nat × Nat :=
  let (g, x) := g.skewed n; let (g, y) := g.skewed n; (g, x, y)

/-- 90% within the same block of 64 consecutive elements, 10% uniform. -/
def Rng.clusteredPair (g : Rng) (n : Nat) : Rng × Nat × Nat :=
  let (g, x) := g.below n
  let (g, c) := g.below 10
  if c == 0 then let (g, y) := g.below n; (g, x, y)
  else let (g, d) := g.below 64; (g, x, min (n - 1) (x / 64 * 64 + d))

structure Pairs where
  xs : Array Nat
  ys : Array Nat

def genPairs (g : Rng) (m : Nat) (draw : Rng → Rng × Nat × Nat) : Rng × Pairs := Id.run do
  let mut (g, xs, ys) := (g, Array.mkEmpty m, Array.mkEmpty m)
  for _ in [0:m] do
    let (g', x, y) := draw g
    g := g'; xs := xs.push x; ys := ys.push y
  return (g, ⟨xs, ys⟩)

/-- Fisher–Yates shuffle. -/
def Pairs.shuffle (p : Pairs) (g : Rng) : Rng × Pairs := Id.run do
  let mut (g, xs, ys) := (g, p.xs, p.ys)
  for k in [1:xs.size] do
    let (g', j) := g.below (k + 1)
    g := g'; xs := xs.swapIfInBounds k j; ys := ys.swapIfInBounds k j
  return (g, ⟨xs, ys⟩)

/-- The edges of a `√n × √n` grid, row-major indices. -/
def gridPairs (n : Nat) : Pairs := Id.run do
  let s := n.sqrt
  let mut (xs, ys) := (#[], #[])
  for i in [0:s*s] do
    if i % s + 1 < s then xs := xs.push i; ys := ys.push (i + 1)
    if i + s < s * s then xs := xs.push i; ys := ys.push (i + s)
  return ⟨xs, ys⟩

structure Input where
  n : Nat
  uniform : Pairs    -- 4n
  grid : Pairs       -- grid edges, shuffled
  skewed : Pairs     -- 4n
  clustered : Pairs  -- 3n

def Input.gen (n : Nat) (seed : UInt64 := 1) : Input :=
  let g := Rng.ofSeed seed
  let (g, uniform) := genPairs g (4 * n) (·.pair n)
  let (g, grid) := (gridPairs n).shuffle g
  let (g, skewed) := genPairs g (4 * n) (·.skewedPair n)
  let (_, clustered) := genPairs g (3 * n) (·.clusteredPair n)
  { n, uniform, grid, skewed, clustered }

/-! ## Loop shapes -/

/-- Unions on pairs `[lo, hi)`. -/
@[specialize] def unions [ops : Ops σ] (uf : σ) (p : Pairs) (lo hi : Nat) : σ := Id.run do
  let mut uf := uf
  for k in [lo:hi] do uf := ops.union uf p.xs[k]! p.ys[k]!
  return uf

/-- `same` on pairs `[lo, hi)`; counts `true`. -/
@[specialize] def queries [ops : Ops σ] (uf : σ) (p : Pairs) (lo hi : Nat) : σ × Nat := Id.run do
  let mut (uf, c) := (uf, 0)
  for k in [lo:hi] do
    let (uf', b) := ops.same uf p.xs[k]! p.ys[k]!
    uf := uf'; if b then c := c + 1
  return (uf, c)

/-- `unionB` on every pair; counts merges. -/
@[specialize] def merges [ops : Ops σ] (uf : σ) (p : Pairs) : σ × Nat := Id.run do
  let mut (uf, c) := (uf, 0)
  for k in [0:p.xs.size] do
    let (uf', b) := ops.unionB uf p.xs[k]! p.ys[k]!
    uf := uf'; if b then c := c + 1
  return (uf, c)

/-- Union where `isUnion k`, else `same`; counts `true`. -/
@[specialize] def mixed [ops : Ops σ] (uf : σ) (p : Pairs) (isUnion : Nat → Bool) : σ × Nat :=
  Id.run do
  let mut (uf, c) := (uf, 0)
  for k in [0:p.xs.size] do
    if isUnion k then uf := ops.union uf p.xs[k]! p.ys[k]!
    else
      let (uf', b) := ops.same uf p.xs[k]! p.ys[k]!
      uf := uf'; if b then c := c + 1
  return (uf, c)

/-! ## Workloads -/

/-- W1: `n` uniform unions, then `2n` uniform queries. -/
@[specialize] def w1 [ops : Ops σ] (i : Input) (uf : σ) : σ × Nat :=
  queries (unions uf i.uniform 0 i.n) i.uniform i.n (3 * i.n)

/-- W2: `4n` uniform unions. -/
@[specialize] def w2 [ops : Ops σ] (i : Input) (uf : σ) : σ × Nat := merges uf i.uniform

/-- W3: rank worst case: merge `j` with `j+s` for `s = 1, 2, 4, …` (trees of height log n), then
`2n` uniform queries. -/
@[specialize] def w3 [ops : Ops σ] (i : Input) (uf : σ) : σ × Nat := Id.run do
  let mut (uf, s) := (uf, 1)
  while s < i.n do
    let mut j := 0
    while j + s < i.n do
      uf := ops.union uf j (j + s); j := j + 2 * s
    s := 2 * s
  return queries uf i.uniform 0 (2 * i.n)

/-- W4: `4n` uniform operations, 10% unions. -/
@[specialize] def w4 [ops : Ops σ] (i : Input) (uf : σ) : σ × Nat := mixed uf i.uniform (· % 10 == 0)

/-- W5: unions along the edges of a grid, in random order (locality). -/
@[specialize] def w5 [ops : Ops σ] (i : Input) (uf : σ) : σ × Nat := merges uf i.grid

/-- W6: `4n` skewed operations, alternating union and `same`. -/
@[specialize] def w6 [ops : Ops σ] (i : Input) (uf : σ) : σ × Nat := mixed uf i.skewed (· % 2 == 0)

/-- W7: `n` clustered unions, then `2n` clustered queries. -/
@[specialize] def w7 [ops : Ops σ] (i : Input) (uf : σ) : σ × Nat :=
  queries (unions uf i.clustered 0 i.n) i.clustered i.n (3 * i.n)

end LeanUnionFindBench
