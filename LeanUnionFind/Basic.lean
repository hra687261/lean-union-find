import LeanUnionFind.WF

namespace LeanUnionFind

structure UF where
  parent : Array Nat
  rank   : Array Nat
  numClasses : Nat
  maxRank : Nat
  wf : WF parent rank maxRank
  numClasses_eq : numClasses = numRoots parent

def UF.init (n : Nat) : UF where
  parent := Array.range n
  rank := Array.replicate n 0
  numClasses := n
  maxRank := 0
  wf := WF.init n
  numClasses_eq := (numRoots_range n).symm

/-- Representative of `i` (the root of the tree representing its class), without
    modifying the structure. -/
def UF.root (uf : UF) (i : Nat) (h : i < uf.parent.size) : Nat :=
  let p := uf.parent[i]
  if hp : p = i then i else uf.root p (uf.wf.parent_valid i h)
termination_by uf.maxRank - uf.rank[i]!
decreasing_by exact uf.wf.parent_decreasing h hp

/-- Representative of `i`, with path halving: each visited node is linked to its
    grandparent. -/
def UF.find (uf : UF) (i : Nat) (h : i < uf.parent.size) : UF × Nat :=
  let p := uf.parent[i]
  if hp : p = i then (uf, p) else
  have hpar : p < uf.parent.size := uf.wf.parent_valid i h
  let gp := uf.parent[p]
  let uf' := { uf with
    parent := uf.parent.set! i gp,
    wf := uf.wf.halve h,
    numClasses_eq := by
      rw [numRoots_set_nonroot h hp (uf.wf.grandparent_ne h hp), uf.numClasses_eq] }
  find uf' gp (by simpa [uf'] using uf.wf.parent_valid p hpar)
termination_by uf.maxRank - uf.rank[i]!
decreasing_by exact uf.wf.grandparent_decreasing h hp

/-- `find` keeps the number of nodes. -/
theorem UF.find_size (uf : UF) (i : Nat) (h : i < uf.parent.size) :
    (uf.find i h).1.parent.size = uf.parent.size := by
  fun_induction UF.find uf i h with
  | case1 => rfl
  | case2 uf i h p hp hpar gp uf' ih => simpa [uf'] using ih

/-- `r` is a node and its own parent. -/
structure UF.IsRoot (uf : UF) (r : Nat) : Prop where
  lt : r < uf.parent.size
  parent_eq : uf.parent[r] = r

/-- The node returned by `find` is a root of the updated structure. -/
theorem UF.find_isRoot (uf : UF) (i : Nat) (h : i < uf.parent.size) :
    (uf.find i h).1.IsRoot (uf.find i h).2 := by
  fun_induction UF.find uf i h with
  | case1 uf i h p hp => exact ⟨by grind, by grind⟩
  | case2 uf i h p hp hpar gp uf' ih => exact ih

/-- `find` keeps existing roots as roots. -/
theorem UF.find_keeps_isRoot (uf : UF) (i : Nat) (h : i < uf.parent.size) {r : Nat}
    (hr : uf.IsRoot r) : (uf.find i h).1.IsRoot r := by
  fun_induction UF.find uf i h with
  | case1 => exact hr
  | case2 uf i h p hp hpar gp uf' ih =>
    have ⟨_, _⟩ := hr
    exact ih ⟨by grind, by grind⟩

/-- Merges the classes of two distinct roots by linking the one with the lower rank to the other. -/
def UF.link (uf : UF) (iRoot jRoot : Nat)
    (hiRoot : uf.IsRoot iRoot) (hjRoot : uf.IsRoot jRoot) (hne : iRoot ≠ jRoot) : UF :=
  have hi' : iRoot < uf.rank.size := uf.wf.size_eq ▸ hiRoot.lt
  have hj' : jRoot < uf.rank.size := uf.wf.size_eq ▸ hjRoot.lt
  let iRank := uf.rank[iRoot]
  let jRank := uf.rank[jRoot]
  if hlt : iRank < jRank then
    { uf with
      parent := uf.parent.set! iRoot jRoot,
      numClasses := uf.numClasses - 1,
      wf := uf.wf.link hi' hj' hlt,
      numClasses_eq := by
        rw [numRoots_set_root hiRoot.lt hiRoot.parent_eq hne.symm, uf.numClasses_eq] }
  else if hgt : iRank > jRank then
    { uf with
      parent := uf.parent.set! jRoot iRoot,
      numClasses := uf.numClasses - 1,
      wf := uf.wf.link hj' hi' hgt,
      numClasses_eq := by
        rw [numRoots_set_root hjRoot.lt hjRoot.parent_eq hne, uf.numClasses_eq] }
  else
    { uf with
      parent := uf.parent.set! jRoot iRoot,
      rank := uf.rank.set! iRoot (iRank + 1),
      numClasses := uf.numClasses - 1,
      maxRank := max uf.maxRank (iRank + 1),
      wf := uf.wf.linkEq hiRoot.lt hne hiRoot.parent_eq hi' hj' (by omega),
      numClasses_eq := by
        rw [numRoots_set_root hjRoot.lt hjRoot.parent_eq hne, uf.numClasses_eq] }

/-- Merges the classes of `i` and `j` (by rank).
    Returns `true` iff they were different (i.e. the merger actually occurred).
-/
def UF.union (uf : UF) (i j : Nat) (hi : i < uf.parent.size) (hj : j < uf.parent.size) :
    UF × Bool :=
  match h₁ : uf.find i hi with
  | (uf₁, iRoot) =>
  match h₂ : uf₁.find j (by have := uf.find_size i hi; grind) with
  | (uf₂, jRoot) =>
  if hne : iRoot = jRoot then (uf₂, false)
  else
    -- `iRoot` is a root after the first `find`, and the second one keeps it a root
    have hiRoot : uf₂.IsRoot iRoot := by
      have := uf.find_isRoot i hi
      have := uf₁.find_keeps_isRoot j (r := iRoot)
      grind
    have hjRoot : uf₂.IsRoot jRoot := by
      have := uf₁.find_isRoot j
      grind
    (uf₂.link iRoot jRoot hiRoot hjRoot hne, true)

/-- Whether `i` and `j` are in the same class. -/
def UF.same (uf : UF) (i j : Nat) (hi : i < uf.parent.size) (hj : j < uf.parent.size) :
    UF × Bool :=
  match h₁ : uf.find i hi with
  | (uf₁, iRoot) =>
  match uf₁.find j (by have := uf.find_size i hi; grind) with
  | (uf₂, jRoot) => (uf₂, iRoot == jRoot)

/-- The classes, as lists of elements, grouped by root. -/
def UF.classes (uf: UF): List (List Nat) := Id.run do
  let n := uf.parent.size
  let mut byRoot : Array (List Nat) := Array.replicate n []
  for h : i in (List.range n).reverse do
    byRoot := byRoot.modify (uf.root i (by simpa using h)) (i :: ·)
  return byRoot.toList.filter (!·.isEmpty)

end LeanUnionFind
