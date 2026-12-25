/-! # The union-find invariant

`WF` ("well-formed") is stated on plain arrays, with one lemma per update made in `Basic.lean`. -/

namespace LeanUnionFind

/-- `parent` and `rank` represent a valid union-find. Roots are their own parent. -/
structure WF (parent rank : Array Nat) (maxRank : Nat) : Prop where
  size_eq : parent.size = rank.size
  parent_valid : ∀ i (h : i < parent.size), parent[i] < parent.size
  rank_lt_parent : ∀ i (h : i < parent.size),
    parent[i] ≠ i → rank[i] < rank[parent[i]]'(size_eq ▸ parent_valid i h)
  rank_le_max : ∀ i (h : i < parent.size), rank[i] ≤ maxRank

variable {parent rank : Array Nat} {maxRank : Nat}

/-- The initial state is well-formed: `n` nodes, each alone in its class. -/
theorem WF.init (n : Nat) : WF (Array.range n) (Array.replicate n 0) 0 := by
  constructor <;> simp

/-- Adding a node, alone in its class, preserves `WF`. -/
theorem WF.push (wf : WF parent rank maxRank) :
    WF (parent.push parent.size) (rank.push 0) maxRank := by
  have ⟨size_eq, valid, lt, le⟩ := wf
  constructor <;> grind

/-- Linking `i` to its grandparent preserves `WF`: ranks still increase, because
    `rank[i] < rank[p] ≤ rank[gp]`, where `p` is the parent of `i` and `gp` its grandparent. -/
theorem WF.halve (wf : WF parent rank maxRank) {i : Nat} (h : i < parent.size) :
    have := wf.parent_valid i h
    WF (parent.set! i parent[parent[i]]) rank maxRank := by
  have ⟨size_eq, valid, lt, le⟩ := wf
  constructor <;> grind

/-- Linking `a` under a node `b` of higher rank preserves `WF`. -/
theorem WF.link (wf : WF parent rank maxRank) {a b : Nat} (ha : a < rank.size)
    (hb : b < rank.size) (h : rank[a] < rank[b]) :
    WF (parent.set! a b) rank maxRank := by
  have ⟨size_eq, valid, lt, le⟩ := wf
  constructor <;> grind

/-- Linking `b` under a root `a` of equal rank, whose rank goes up by one, preserves `WF`.
    `a` must be a root: otherwise its new rank could reach its parent's. -/
theorem WF.linkEq (wf : WF parent rank maxRank) {a b : Nat} (ha : a < parent.size)
    (hne : a ≠ b) (root : parent[a] = a)
    (ha' : a < rank.size) (hb : b < rank.size) (h : rank[a] = rank[b]) :
    WF (parent.set! b a) (rank.set! a (rank[a] + 1)) (max maxRank (rank[a] + 1)) := by
  have ⟨size_eq, valid, lt, le⟩ := wf
  constructor <;> grind

/-! ## Termination: `maxRank - rank[i]` decreases on the way to the root -/

theorem WF.parent_decreasing (wf : WF parent rank maxRank) {i : Nat}
    (h : i < parent.size) (hp : parent[i] ≠ i) :
    maxRank - rank[parent[i]]! < maxRank - rank[i]! := by
  have ⟨size_eq, valid, lt, le⟩ := wf
  grind

theorem WF.grandparent_decreasing (wf : WF parent rank maxRank) {i : Nat}
    (h : i < parent.size) (hp : parent[i] ≠ i) :
    have := wf.parent_valid i h
    maxRank - rank[parent[parent[i]]]! < maxRank - rank[i]! := by
  have ⟨size_eq, valid, lt, le⟩ := wf
  grind

/-- The grandparent of a non-root is another node. -/
theorem WF.grandparent_ne (wf : WF parent rank maxRank) {i : Nat}
    (h : i < parent.size) (hp : parent[i] ≠ i) :
    have := wf.parent_valid i h
    parent[parent[i]] ≠ i := by
  have := wf.grandparent_decreasing h hp
  grind

/-! ## Number of roots -/

/-- The number of nodes that are their own parent. -/
def numRoots (parent : Array Nat) : Nat :=
  (List.range parent.size).countP fun i => parent[i]! = i

theorem numRoots_range (n : Nat) : numRoots (Array.range n) = n := by
  simp only [numRoots, Array.size_range]
  rw [List.countP_eq_length.2] <;> simp +contextual

/-- Adding a node that is its own parent adds one root. -/
theorem numRoots_push : numRoots (parent.push parent.size) = numRoots parent + 1 := by
  simp only [numRoots, Array.size_push, List.range_succ, List.countP_append]
  congr 1
  · apply List.countP_congr
    grind
  · simp

/-- Changing the parent of a non-root, without making it a root, keeps the number of roots. -/
theorem numRoots_set_nonroot {i p : Nat} (h : i < parent.size) (hi : parent[i] ≠ i)
    (hp : p ≠ i) : numRoots (parent.set! i p) = numRoots parent := by
  simp only [numRoots, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  apply List.countP_congr
  grind

/-- Giving a root another parent removes one root. -/
theorem numRoots_set_root {i p : Nat} (h : i < parent.size) (hi : parent[i] = i)
    (hp : p ≠ i) : numRoots (parent.set! i p) = numRoots parent - 1 := by
  have key : ∀ n, (List.range n).countP (fun j => parent[j]! = j) =
      (List.range n).countP (fun j => (parent.set! i p)[j]! = j) + if i < n then 1 else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp only [List.range_succ, List.countP_append, ih]; grind
  simp only [numRoots, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at *
  grind

end LeanUnionFind
