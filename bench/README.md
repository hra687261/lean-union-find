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
| `LeanUnionFindBench/Variants.lean` | `class Ops σ` and the implementations: `batteries`, `uf`, `bytes`, `size` |
| `LeanUnionFindBench/Workloads.lean` | PRNG, inputs, workloads W1 random, W2 unions only, W3 rank worst case, W4 10% union, W5 grid, W6 skewed, W7 clustered |
| `LeanUnionFindBench/Main.lean` | `bench`: minimum times; checks that all implementations give the same checksums |

## Results

Measured on one core. Times cover the operations only: creating the structure and reading
`numClasses` are not timed.

- `uf` is 2.2-3.9x faster than Batteries at n = 10⁵, and 3.6-5.9x faster at n = 10⁶ and 4·10⁶, on
  all seven workloads. The gap doesn't shrink with locality (W5, W7) or skew (W6).
- The variants are close: at n ≥ 10⁶, `bytes` is 4-20% faster than `uf`, and `size` 1-11% faster. Path
  splitting and full compression were also tried: they tie with halving, so they were removed.
- Decision: one implementation, path halving + union by rank, `Array Nat`.

Minimum ms at n = 10⁶:

| impl | W1 | W2 | W3 | W4 | W5 | W6 | W7 |
|---|---|---|---|---|---|---|---|
| batteries | 788 | 1156 | 653 | 618 | 654 | 834 | 797 |
| uf | 157 | 195 | 115 | 170 | 119 | 174 | 154 |
| bytes | 140 | 168 | 109 | 156 | 96 | 158 | 133 |
| size | 155 | 185 | 111 | 163 | 113 | 168 | 147 |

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
