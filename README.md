# LeanUnionFind

A union-find (disjoint sets) data structure in Lean 4, proved correct.

A union-find represents an equivalence relation: it splits elements into classes (disjoint sets),
and can quickly merge two classes or tell whether two elements are in the same one.

This library uses path halving and union by rank on two flat arrays.

## Usage

In your `lakefile.toml`:

```toml
[[require]]
name = "LeanUnionFind"
git = "https://github.com/hra687261/lean-union-find"
rev = "main"
```

```lean
import LeanUnionFind
open LeanUnionFind

def uf := UF.init 4              -- {0} {1} {2} {3}
def merged := (uf.union 0 1).1   -- {0, 1} {2} {3}

#eval merged.classes      -- [[0, 1], [2], [3]]
#eval merged.numClasses   -- 3

example : merged.Equiv 0 1 :=
  (UF.equiv_union ..).2 (.inr (.inl ⟨rfl, rfl⟩))
```

| Operation | Returns |
|---|---|
| `UF.init n` | `n` nodes, `0` to `n - 1`, each one alone in its class |
| `UF.empty` | no nodes |
| `uf.push` | the updated structure, and the new node, alone in its class |
| `uf.find i` | the updated structure and the representative of `i` |
| `uf.union i j` | the updated structure, and `true` if `i` and `j` were in different classes |
| `uf.same i j` | the updated structure, and `true` if `i` and `j` are in the same class |
| `uf.numClasses` | the number of classes |
| `uf.classes` | the classes, as lists |

Nodes must be proved to be in range (`i < uf.size`). Lean finds the proofs itself in simple
cases, like the one above. Otherwise, pass them as extra arguments:

```lean
#eval (uf.union 2 3 (by decide) (by decide)).1.classes   -- [[0], [1], [2, 3]]
```

Or use `find!`, `union!` and `same!`, which check the range at run time, and panic if it's wrong:

```lean
#eval (uf.union! 2 3).1.classes   -- [[0], [1], [2, 3]]
```

**For speed**, use only the returned structure after each operation. If the old one is still used
later, the result is correct, but Lean has to copy whole arrays instead of updating them in place.

## What is proved

- Every operation terminates and keeps the structure valid.
- `push` adds a node alone in its class, and changes no other class.
- `find` returns the representative of `i`.
- `same` returns `true` exactly when `i` and `j` are in the same class.
- `union` merges the classes of `i` and `j`, and nothing else.
- `classes` lists exactly the classes, and `numClasses` is their number.

The statements are at the top of [Lemmas.lean](LeanUnionFind/Lemmas.lean).
Time complexity isn't proved.

## Performance

[bench/](bench/) compares this library with `Batteries.UnionFind` on synthetic workloads
of 10⁵ to 4·10⁶ nodes, and shows that it's about twice as fast.

## TODO

Possible variants, measured in [bench/](bench/) but not proved:

- **Ranks as bytes**: store each rank in 1 byte instead of 8. 4-20% faster from 10⁶ nodes, no change at 10⁵.
- **Union by size**: store class sizes instead of ranks, which would also give the size of a class.
  1-11% faster from 10⁶ nodes, no change at 10⁵.

## License

Apache 2.0, see [LICENSE](LICENSE).
