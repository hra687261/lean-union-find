import LeanUnionFind.WF

namespace LeanUnionFind

/-- A union-find over the nodes `0`, ..., `uf.size - 1`, with path halving and union by rank.

After an operation, use only the structure it returns. If the old one is still used later, the
result is correct, but the arrays are copied instead of being updated in place, which is slow. -/
structure UF where
  /-- The parent of each node. Roots are their own parent. -/
  parent : Array Nat
  /-- The rank of each node, an upper bound on the height of its tree. -/
  rank   : Array Nat
  /-- The number of classes. -/
  numClasses : Nat
  /-- An upper bound on the ranks. Only used to prove that `find` and `root` terminate. -/
  maxRank : Nat
  /-- The arrays represent a valid union-find. -/
  wf : WF parent rank maxRank
  /-- There is one root per class. -/
  numClasses_eq : numClasses = numRoots parent

namespace UF

/-- Number of nodes. The nodes are `0`, ..., `uf.size - 1`. -/
abbrev size (uf : UF) : Nat := uf.parent.size

/-- Tries to prove that a node is in range.
    It is used as the proof by default for `find`, `union` and `same`. -/
macro "uf_range" : tactic => `(tactic| first | assumption | grind | decide)

/-- `n` nodes, each one alone in its class. -/
def init (n : Nat) : UF where
  parent := Array.range n
  rank := Array.replicate n 0
  numClasses := n
  maxRank := 0
  wf := WF.init n
  numClasses_eq := (numRoots_range n).symm

/-- The structure with no nodes. Use `push` to add some. -/
def empty : UF := init 0

/-- Adds a node, alone in its class. Returns the new node, which is `uf.size`.
    Inlined, so that the pair isn't allocated when the caller takes it apart right away. -/
@[inline] def push (uf : UF) : UF × Nat :=
  let node := uf.size
  let uf' := { uf with
    parent := uf.parent.push node,
    rank := uf.rank.push 0,
    numClasses := uf.numClasses + 1,
    wf := uf.wf.push,
    numClasses_eq := by rw [numRoots_push, uf.numClasses_eq] }
  (uf', node)

/-- Representative of `i` (the root of the tree representing its class), without
    modifying the structure. -/
def root (uf : UF) (i : Nat) (h : i < uf.size) : Nat :=
  let p := uf.parent[i]
  if hp : p = i then i else uf.root p (uf.wf.parent_valid i h)
termination_by uf.maxRank - uf.rank[i]!
decreasing_by exact uf.wf.parent_decreasing h hp

/-- Representative of `i`, with path halving: each visited node is linked to its
    grandparent. -/
def find (uf : UF) (i : Nat) (h : i < uf.size := by uf_range) : UF × Nat :=
  let p := uf.parent[i]
  if hp : p = i then (uf, p) else
  have hpar : p < uf.size := uf.wf.parent_valid i h
  let gp := uf.parent[p]
  let uf' := { uf with
    parent := uf.parent.set! i gp,
    wf := uf.wf.halve h,
    numClasses_eq := by
      rw [numRoots_set_nonroot h hp (uf.wf.grandparent_ne h hp), uf.numClasses_eq] }
  find uf' gp (by simpa [uf', size] using uf.wf.parent_valid p hpar)
termination_by uf.maxRank - uf.rank[i]!
decreasing_by exact uf.wf.grandparent_decreasing h hp

/-- `find` keeps the number of nodes. -/
@[grind =] theorem find_size (uf : UF) (i : Nat) (h : i < uf.size) :
    (uf.find i h).1.size = uf.size := by
  fun_induction find uf i h with
  | case1 => rfl
  | case2 uf i h p hp hpar gp uf' ih => simpa [uf', size] using ih

/-- `r` is a node and its own parent. -/
structure IsRoot (uf : UF) (r : Nat) : Prop where
  lt : r < uf.size
  parent_eq : uf.parent[r] = r

/-- The node returned by `find` is a root of the updated structure. -/
theorem find_isRoot (uf : UF) (i : Nat) (h : i < uf.size) :
    (uf.find i h).1.IsRoot (uf.find i h).2 := by
  fun_induction find uf i h with
  | case1 uf i h p hp => exact ⟨by grind, by grind⟩
  | case2 uf i h p hp hpar gp uf' ih => exact ih

/-- `find` keeps existing roots as roots. -/
theorem find_keeps_isRoot (uf : UF) (i : Nat) (h : i < uf.size) {r : Nat}
    (hr : uf.IsRoot r) : (uf.find i h).1.IsRoot r := by
  fun_induction find uf i h with
  | case1 => exact hr
  | case2 uf i h p hp hpar gp uf' ih =>
    have ⟨_, _⟩ := hr
    exact ih ⟨by grind, by grind⟩

/-- Merges the classes of two distinct roots by linking the one with the lower rank to the other. -/
def link (uf : UF) (root₁ root₂ : Nat)
    (hroot₁ : uf.IsRoot root₁) (hroot₂ : uf.IsRoot root₂) (hne : root₁ ≠ root₂) : UF :=
  have lt₁ : root₁ < uf.rank.size := uf.wf.size_eq ▸ hroot₁.lt
  have lt₂ : root₂ < uf.rank.size := uf.wf.size_eq ▸ hroot₂.lt
  let rank₁ := uf.rank[root₁]
  let rank₂ := uf.rank[root₂]
  if hlt : rank₁ < rank₂ then
    { uf with
      parent := uf.parent.set! root₁ root₂,
      numClasses := uf.numClasses - 1,
      wf := uf.wf.link lt₁ lt₂ hlt,
      numClasses_eq := by
        rw [numRoots_set_root hroot₁.lt hroot₁.parent_eq hne.symm, uf.numClasses_eq] }
  else if hgt : rank₁ > rank₂ then
    { uf with
      parent := uf.parent.set! root₂ root₁,
      numClasses := uf.numClasses - 1,
      wf := uf.wf.link lt₂ lt₁ hgt,
      numClasses_eq := by
        rw [numRoots_set_root hroot₂.lt hroot₂.parent_eq hne, uf.numClasses_eq] }
  else
    { uf with
      parent := uf.parent.set! root₂ root₁,
      rank := uf.rank.set! root₁ (rank₁ + 1),
      numClasses := uf.numClasses - 1,
      maxRank := max uf.maxRank (rank₁ + 1),
      wf := uf.wf.linkEq hroot₁.lt hne hroot₁.parent_eq lt₁ lt₂ (by omega),
      numClasses_eq := by
        rw [numRoots_set_root hroot₂.lt hroot₂.parent_eq hne, uf.numClasses_eq] }

/-- `link` changes one entry of `parent`: one root goes under the other. -/
theorem link_parent {uf : UF} {root₁ root₂ : Nat}
    (hroot₁ : uf.IsRoot root₁) (hroot₂ : uf.IsRoot root₂) (hne : root₁ ≠ root₂) :
    (uf.link root₁ root₂ hroot₁ hroot₂ hne).parent = uf.parent.set! root₁ root₂ ∨
    (uf.link root₁ root₂ hroot₁ hroot₂ hne).parent = uf.parent.set! root₂ root₁ := by
  fun_cases link uf root₁ root₂ hroot₁ hroot₂ hne <;> simp

theorem link_size {uf : UF} {root₁ root₂ : Nat}
    (hroot₁ : uf.IsRoot root₁) (hroot₂ : uf.IsRoot root₂) (hne : root₁ ≠ root₂) :
    (uf.link root₁ root₂ hroot₁ hroot₂ hne).size = uf.size := by
  rcases link_parent hroot₁ hroot₂ hne with h | h <;> simp [size, h]

/-- Like `link`, but also returns the root that was replaced, then the one that replaced it.
    Useful to keep data for each class, stored at its representative.
    Inlined, so that the result isn't allocated when the caller takes it apart right away.
-/
@[inline] def linkGetSubst (uf : UF) (root₁ root₂ : Nat)
    (hroot₁ : uf.IsRoot root₁) (hroot₂ : uf.IsRoot root₂) (hne : root₁ ≠ root₂) : UF × Nat × Nat :=
  let uf' := uf.link root₁ root₂ hroot₁ hroot₂ hne
  have lt₁ : root₁ < uf'.size := link_size hroot₁ hroot₂ hne ▸ hroot₁.lt
  if uf'.parent[root₁] = root₁ then (uf', root₂, root₁) else (uf', root₁, root₂)

/-- Merges the classes of `i` and `j` (by rank).
    Returns `true` iff they were different (i.e. the merger actually occurred).
-/
def union (uf : UF) (i j : Nat) (hi : i < uf.size := by uf_range)
    (hj : j < uf.size := by uf_range) : UF × Bool :=
  match h₁ : uf.find i hi with
  | (uf₁, root₁) =>
  match h₂ : uf₁.find j with
  | (uf₂, root₂) =>
  if hne : root₁ = root₂ then (uf₂, false)
  else
    -- `root₁` is a root after the first `find`, and the second one keeps it a root
    have hroot₁ : uf₂.IsRoot root₁ := by
      have := uf.find_isRoot i hi
      have := uf₁.find_keeps_isRoot j (r := root₁)
      grind
    have hroot₂ : uf₂.IsRoot root₂ := by
      have := uf₁.find_isRoot j
      grind
    (uf₂.link root₁ root₂ hroot₁ hroot₂ hne, true)

/-- Whether `i` and `j` are in the same class. -/
def same (uf : UF) (i j : Nat) (hi : i < uf.size := by uf_range)
    (hj : j < uf.size := by uf_range) : UF × Bool :=
  match h₁ : uf.find i hi with
  | (uf₁, root₁) =>
  match uf₁.find j with
  | (uf₂, root₂) => (uf₂, root₁ == root₂)

/-! ## Range checked at run time

Instead of a range proof, these panic if a node is out of range: they print an error, and the
program goes on with the structure unchanged. -/

/-- Like `find`, but panics if `i` is out of range, and returns `i`. -/
def find! (uf : UF) (i : Nat) : UF × Nat :=
  if h : i < uf.size then uf.find i h
  else @panic _ ⟨(uf, i)⟩ "UF.find!: node out of range"

/-- Like `union`, but panics if `i` or `j` is out of range, and returns `false`. -/
def union! (uf : UF) (i j : Nat) : UF × Bool :=
  if h : i < uf.size ∧ j < uf.size then uf.union i j h.1 h.2
  else @panic _ ⟨(uf, false)⟩ "UF.union!: node out of range"

/-- Like `same`, but panics if `i` or `j` is out of range, and returns `false`. -/
def same! (uf : UF) (i j : Nat) : UF × Bool :=
  if h : i < uf.size ∧ j < uf.size then uf.same i j h.1 h.2
  else @panic _ ⟨(uf, false)⟩ "UF.same!: node out of range"

/-! ## Display -/

/-- The classes, as lists of elements, grouped by root. -/
def classes (uf: UF): List (List Nat) := Id.run do
  let n := uf.size
  let mut byRoot : Array (List Nat) := Array.replicate n []
  for h : i in (List.range n).reverse do
    byRoot := byRoot.modify (uf.root i (by simpa using h)) (i :: ·)
  return byRoot.toList.filter (!·.isEmpty)

end UF

end LeanUnionFind
