# `bench/`: benchmark

A separate Lake package (`LeanUnionFindBench`) that compares `LeanUnionFind` with
`Batteries.UnionFind`. It is separate so that users of the library don't have to fetch Batteries.

## Usage

```sh
taskset -c 2 lake exe bench 1000000 7   # bench [n] [rounds], defaults 10⁶ and 5
```

## Files

| File | Contents |
|---|---|
| `LeanUnionFindBench/Variants.lean` | `class Ops σ` and the implementations: `batteries`, `proto`, `bytes`, `size` |
| `LeanUnionFindBench/Workloads.lean` | PRNG, inputs, workloads W1 random, W2 unions only, W3 rank worst case, W4 10% union, W5 grid, W6 skewed, W7 clustered |
| `LeanUnionFindBench/Main.lean` | `bench`: minimum times; checks that all implementations give the same checksums |

## Results

Measured on one core. Times cover the operations only: creating the structure and reading
`numClasses` are not timed.

- `proto` is 2-4x faster than Batteries at n = 10⁵, and 3.9-6.9x faster at n = 10⁶ and 4·10⁶, on
  all seven workloads. The gap doesn't shrink with locality (W5, W7) or skew (W6).
- The variants are close: at large n, `bytes` is 0-24% faster than `proto`, and `size` ranges from 22%
  faster to 9% slower. Noise is up to 17%. Path splitting and full compression were also tried: they tie
  with halving, so they were removed.
- Decision: one implementation, path halving + union by rank, `Array Nat`.

Minimum ms at n = 10⁶:

| impl | W1 | W2 | W3 | W4 | W5 | W6 | W7 |
|---|---|---|---|---|---|---|---|
| batteries | 978 | 1508 | 758 | 776 | 813 | 1054 | 1159 |
| proto | 203 | 245 | 123 | 199 | 125 | 197 | 167 |
| bytes | 158 | 185 | 116 | 170 | 104 | 170 | 139 |

Inputs are synthetic; there's no trace from a real application yet.

## Notes

- `Ops` must stay a class: the compiler specializes on instance arguments, not on plain structure
  arguments (2x slower).
- A workload gets its structure as an argument (`runNow w uf`). A structure captured in a closure
  is shared, so its first write would copy it.
- Timings are noisy on a laptop: trust the minimum and treat differences under about 15% as ties.
- Sharing check: wrap a `set!` target in `dbgTraceIfShared "msg"`, run `bench`, and expect no
  output.
- New implementation: define `myOps : Ops MyUF`, then add it to `impls` and `roundAll` (`Main.lean`).
