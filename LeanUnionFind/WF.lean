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

/-- The initial state is well-formed: `n` nodes, each alone in its class. -/
theorem WF.init (n : Nat) : WF (Array.range n) (Array.replicate n 0) 0 where
  size_eq := by simp
  parent_valid := by simp
  rank_lt_parent := by simp
  rank_le_max := by simp

/-- Linking `i` to its grandparent preserves `WF`. -/
theorem WF.halve {parent rank : Array Nat} {maxRank : Nat}
    (wf : WF parent rank maxRank) (i : Nat) :
    WF (parent.set! i parent[parent[i]!]!) rank maxRank where
  size_eq := by simp [wf.size_eq]
  parent_valid := by
    have valid := wf.parent_valid
    grind
  rank_lt_parent := by
    have size_eq := wf.size_eq
    have valid := wf.parent_valid
    have lt := wf.rank_lt_parent
    grind
  rank_le_max := by
    have le := wf.rank_le_max
    simpa using le

/-- Linking `a` under a node of higher rank preserves `WF`. -/
theorem WF.link {parent rank : Array Nat} {maxRank : Nat}
    (wf : WF parent rank maxRank) {a b : Nat} (h : rank[a]! < rank[b]!) :
    WF (parent.set! a b) rank maxRank where
  size_eq := by simp [wf.size_eq]
  parent_valid := by
    have hb : b < parent.size := by
      rw [wf.size_eq]
      by_cases hb : b < rank.size
      · exact hb
      · simp [getElem!_neg, hb] at h
    intro j hj
    have valid := wf.parent_valid j (by simpa using hj)
    grind
  rank_lt_parent := by
    have size_eq := wf.size_eq
    have valid := wf.parent_valid
    have lt := wf.rank_lt_parent
    grind
  rank_le_max := by simpa using wf.rank_le_max

/-- Linking `b` under a root `a` of equal rank, whose rank goes up by one, preserves `WF`. -/
theorem WF.linkEq {parent rank : Array Nat} {maxRank : Nat}
    (wf : WF parent rank maxRank) {a b : Nat}
    (hne : a ≠ b) (root : parent[a]! = a) (h : rank[a]! = rank[b]!) :
    WF (parent.set! b a) (rank.set! a (rank[a]! + 1)) (max maxRank (rank[a]! + 1)) where
  size_eq := by simp [wf.size_eq]
  parent_valid := by
    intro j hj
    have hj : j < parent.size := by simpa using hj
    have ha : a < parent.size := by
      by_cases ha : a < parent.size
      · exact ha
      · simp [getElem!_neg, ha] at root  -- out of range: parent[a]! = 0
        omega
    have valid := wf.parent_valid j hj
    grind
  rank_lt_parent := by
    have size_eq := wf.size_eq
    have valid := wf.parent_valid
    have lt := wf.rank_lt_parent
    grind
  rank_le_max := by
    have size_eq := wf.size_eq
    have le := wf.rank_le_max
    grind

/-! ## Termination: `maxRank - rank[i]` decreases on the way to the root -/

theorem WF.parent_decreasing {parent rank : Array Nat} {maxRank : Nat}
    (wf : WF parent rank maxRank) {i : Nat} (h : i < parent.size) (hp : parent[i] ≠ i) :
    maxRank - rank[parent[i]]! < maxRank - rank[i]! := by
  have size_eq := wf.size_eq
  have valid := wf.parent_valid
  have lt := wf.rank_lt_parent
  have le := wf.rank_le_max
  grind

theorem WF.grandparent_decreasing {parent rank : Array Nat} {maxRank : Nat}
    (wf : WF parent rank maxRank) {i : Nat} (h : i < parent.size) (hp : parent[i] ≠ i) :
    maxRank - rank[parent[parent[i]]!]! < maxRank - rank[i]! := by
  have size_eq := wf.size_eq
  have valid := wf.parent_valid
  have lt := wf.rank_lt_parent
  have le := wf.rank_le_max
  grind

end LeanUnionFind
