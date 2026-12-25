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

end LeanUnionFind
