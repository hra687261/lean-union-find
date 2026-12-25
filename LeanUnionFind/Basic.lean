import LeanUnionFind.WF

namespace LeanUnionFind

structure UF where
  parent : Array Nat
  rank   : Array Nat
  numClasses : Nat
  maxRank : Nat
  wf : WF parent rank maxRank

def UF.mk' (n : Nat) : UF where
  parent := Array.range n
  rank := Array.replicate n 0
  numClasses := n
  maxRank := 0
  wf := WF.init n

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
    wf := uf.wf.halve h }
  find uf' gp (by simpa [uf'] using uf.wf.parent_valid p hpar)
termination_by uf.maxRank - uf.rank[i]!
decreasing_by exact uf.wf.grandparent_decreasing h hp

/-- `find` keeps the number of nodes. -/
theorem UF.find_size (uf : UF) (i : Nat) (h : i < uf.parent.size) :
    (uf.find i h).1.parent.size = uf.parent.size := by
  fun_induction UF.find uf i h with
  | case1 => rfl
  | case2 uf i h p hp hpar gp uf' ih => simpa [uf'] using ih

/-- `find` returns a node. -/
theorem UF.find_lt (uf : UF) (i : Nat) (h : i < uf.parent.size) :
    (uf.find i h).2 < (uf.find i h).1.parent.size := by
  fun_induction UF.find uf i h with
  | case1 uf i h p hp => grind
  | case2 uf i h p hp hpar gp uf' ih => exact ih

/-- `find` returns a root. -/
theorem UF.find_root (uf : UF) (i : Nat) (h : i < uf.parent.size) :
    (uf.find i h).1.parent[(uf.find i h).2]! = (uf.find i h).2 := by
  fun_induction UF.find uf i h with
  | case1 uf i h p hp => grind
  | case2 uf i h p hp hpar gp uf' ih => exact ih

/-- `find` keeps existing roots as roots. -/
theorem UF.find_keeps_root (uf : UF) (i : Nat) (h : i < uf.parent.size) (r : Nat)
    (hr : uf.parent[r]! = r) : (uf.find i h).1.parent[r]! = r := by
  fun_induction UF.find uf i h with
  | case1 => exact hr
  | case2 uf i h p hp hpar gp uf' ih => apply ih; grind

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
    -- both roots are nodes of `uf₂`
    have ha : iRoot < uf₂.parent.size := by
      have := uf.find_lt i hi
      have := uf₁.find_size j
      grind
    have hb : jRoot < uf₂.parent.size := by
      have := uf₁.find_lt j
      grind
    have hi₂ : iRoot < uf₂.rank.size := uf₂.wf.size_eq ▸ ha
    have hj₂ : jRoot < uf₂.rank.size := uf₂.wf.size_eq ▸ hb
    let iRank := uf₂.rank[iRoot]
    let jRank := uf₂.rank[jRoot]
    if hlt : iRank < jRank then
      ({ uf₂ with
        parent := uf₂.parent.set! iRoot jRoot,
        numClasses := uf₂.numClasses - 1,
        wf := uf₂.wf.link hi₂ hj₂ hlt },
      true)
    else if hgt : iRank > jRank then
      ({ uf₂ with
        parent := uf₂.parent.set! jRoot iRoot,
        numClasses := uf₂.numClasses - 1,
        wf := uf₂.wf.link hj₂ hi₂ hgt },
      true)
    else
      have root : uf₂.parent[iRoot] = iRoot := by
        have root₁ := uf.find_root i hi          -- a root after the first find
        have keeps := uf₁.find_keeps_root j      -- the second find keeps roots
        grind
      ({ uf₂ with
        parent := uf₂.parent.set! jRoot iRoot,
        rank := uf₂.rank.set! iRoot (iRank + 1),
        numClasses := uf₂.numClasses - 1,
        maxRank := max uf₂.maxRank (iRank + 1),
        wf := uf₂.wf.linkEq ha hne root hi₂ hj₂ (by omega) },
      true)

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
