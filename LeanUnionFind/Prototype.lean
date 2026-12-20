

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

partial def UF.find (uf : UF) (i : Nat) : Nat :=
  let r := uf.parent[i]!
  if r == i then r else UF.find uf r

def UF.union (uf: UF) (i: Nat) (j: Nat): UF :=
  let iRoot := UF.find uf i
  let jRoot := UF.find uf j
  if iRoot == jRoot then uf
  else
    let iRank := uf.rank[iRoot]!
    let jRank := uf.rank[jRoot]!
    if iRank < jRank then
      { uf with
        parent := uf.parent.set! iRoot jRoot,
        numClasses := uf.numClasses - 1 }
    else if iRank > jRank then
      { uf with
        parent := uf.parent.set! jRoot iRoot,
        numClasses := uf.numClasses - 1 }
    else
      { uf with
        parent := uf.parent.set! jRoot iRoot,
        rank := uf.rank.set! iRoot (iRank + 1),
        numClasses := uf.numClasses - 1 }

def UF.same (uf: UF) (i: Nat) (j: Nat): Bool :=
  UF.find uf i == UF.find uf j

/-- The classes, as lists of elements, grouped by root. -/
def UF.classes (uf: UF): List (List Nat) := Id.run do
  let n := uf.parent.size
  let mut byRoot : Array (List Nat) := Array.replicate n []
  for i in (List.range n).reverse do
    byRoot := byRoot.modify (uf.find i) (i :: ·)
  return byRoot.toList.filter (!·.isEmpty)

end Proto


def uf: Proto.UF := ((Proto.UF.union (Proto.UF.union (Proto.UF.mk' 10) 0 1) 2 3))

#eval Proto.UF.classes uf
#eval Proto.UF.same uf 0 1
#eval Proto.UF.same uf 1 2
