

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

partial def UF.root (uf : UF) (i : Nat) : Nat :=
  let p := uf.parent[i]!
  if p == i then i else root uf p

partial def UF.findHalf (uf : UF) (i : Nat) : UF × Nat :=
  let p := uf.parent[i]!
  if p == i then (uf, p) else
  let gp := uf.parent[p]!
  let uf := { uf with
    parent := uf.parent.set! i gp }
  findHalf uf gp

partial def UF.findSplit (uf : UF) (i : Nat) : UF × Nat :=
  let p := uf.parent[i]!
  if p == i then (uf, p) else
  let gp := uf.parent[p]!
  let uf := { uf with
    parent := uf.parent.set! i gp }
  findSplit uf p

partial def UF.findFull (uf : UF) (i : Nat) : UF × Nat :=
  let r := root uf i
  let rec go (uf : UF) (i : Nat) : UF :=
    if i == r then uf else
    let p := uf.parent[i]!
    go { uf with parent := uf.parent.set! i r } p
  (go uf i, r)

def UF.union (uf: UF) (i: Nat) (j: Nat): UF × Bool :=
  let (uf, iRoot) := uf.findHalf i
  let (uf, jRoot) := uf.findHalf j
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
  let (uf, iRoot) := uf.findHalf i
  let (uf, jRoot) := uf.findHalf j
  (uf, iRoot == jRoot)

/-- The classes, as lists of elements, grouped by root. -/
def UF.classes (uf: UF): List (List Nat) := Id.run do
  let n := uf.parent.size
  let mut byRoot : Array (List Nat) := Array.replicate n []
  for i in (List.range n).reverse do
    byRoot := byRoot.modify (uf.root i) (i :: ·)
  return byRoot.toList.filter (!·.isEmpty)



def uf: UF :=
  let uf := (UF.mk' 10)
  ((uf.union 0 1).1.union 2 3).1

#eval uf.classes
#eval (uf.same 0 1).2
#eval (uf.same 1 2).2

end Proto
end LeanUnionFind
