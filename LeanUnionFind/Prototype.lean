

namespace LeanUnionFind.Proto

structure UF where
  parent : Array Nat
  rank   : Array Nat
  numClasses : Nat

def UF.mk' (n: Nat): UF := {
  parent := Array.range n,
  rank := Array.replicate n 0,
  numClasses := n
}

/-- Representative of `i` (the root of the tree representing its class), without
    modifying the structure. -/
partial def UF.root (uf : UF) (i : Nat) : Nat :=
  let p := uf.parent[i]!
  if p == i then i else root uf p

/-- Representative of `i`, with path halving: each visited node is linked to its
    grandparent. -/
partial def UF.find (uf : UF) (i : Nat) : UF × Nat :=
  let p := uf.parent[i]!
  if p == i then (uf, p) else
  let gp := uf.parent[p]!
  let uf := { uf with
    parent := uf.parent.set! i gp }
  find uf gp

/-- Merges the classes of `i` and `j` (by rank).
    Returns `true` iff they were different (i.e. the merger actually occurred).
-/
def UF.union (uf: UF) (i: Nat) (j: Nat): UF × Bool :=
  let (uf, iRoot) := uf.find i
  let (uf, jRoot) := uf.find j
  if iRoot == jRoot then (uf, false)
  else
    let iRank := uf.rank[iRoot]!
    let jRank := uf.rank[jRoot]!
    if iRank < jRank then
      ({ uf with
        parent := uf.parent.set! iRoot jRoot,
        numClasses := uf.numClasses - 1 },
      true)
    else if iRank > jRank then
      ({ uf with
        parent := uf.parent.set! jRoot iRoot,
        numClasses := uf.numClasses - 1 },
      true)
    else
      ({ uf with
        parent := uf.parent.set! jRoot iRoot,
        rank := uf.rank.set! iRoot (iRank + 1),
        numClasses := uf.numClasses - 1 },
      true)

def UF.same (uf: UF) (i: Nat) (j: Nat): UF × Bool :=
  let (uf, iRoot) := uf.find i
  let (uf, jRoot) := uf.find j
  (uf, iRoot == jRoot)

/-- The classes, as lists of elements, grouped by root. -/
def UF.classes (uf: UF): List (List Nat) := Id.run do
  let n := uf.parent.size
  let mut byRoot : Array (List Nat) := Array.replicate n []
  for i in (List.range n).reverse do
    byRoot := byRoot.modify (uf.root i) (i :: ·)
  return byRoot.toList.filter (!·.isEmpty)

end Proto
end LeanUnionFind
