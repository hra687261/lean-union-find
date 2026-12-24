import LeanUnionFind.Prototype
import Batteries.Data.UnionFind

/-! The implementations compared, behind one interface. -/

namespace LeanUnionFindBench
open LeanUnionFind.Proto

-- `Ops` values are passed explicitly (`(ops := ...)`), never synthesized.
set_option warn.classDefReducibility false

/-- What workloads need. A class, so that generic code is specialized per instance. -/
class Ops (σ : Type) where
  create : Nat → σ
  /-- `true` iff a merge happened. -/
  unionB : σ → Nat → Nat → σ × Bool
  union : σ → Nat → Nat → σ := fun uf a b => (unionB uf a b).1
  same : σ → Nat → Nat → σ × Bool
  numClasses : σ → Nat

/-! ## Prototype (`Array Nat` ranks), with each of its `find`s -/

@[specialize] def unionWith (find : UF → Nat → UF × Nat) (uf : UF) (i j : Nat) : UF × Bool :=
  let (uf, ri) := find uf i
  let (uf, rj) := find uf j
  if ri == rj then (uf, false) else
  let (ki, kj) := (uf.rank[ri]!, uf.rank[rj]!)
  let k := uf.numClasses - 1
  if ki < kj then ({ uf with parent := uf.parent.set! ri rj, numClasses := k }, true)
  else if kj < ki then ({ uf with parent := uf.parent.set! rj ri, numClasses := k }, true)
  else ({ uf with parent := uf.parent.set! rj ri, rank := uf.rank.set! ri (ki + 1),
                  numClasses := k }, true)

@[specialize] def sameWith (find : UF → Nat → UF × Nat) (uf : UF) (i j : Nat) : UF × Bool :=
  let (uf, ri) := find uf i
  let (uf, rj) := find uf j
  (uf, ri == rj)

@[inline] def opsWith (find : UF → Nat → UF × Nat) : Ops UF :=
  { create := UF.mk', unionB := unionWith find, same := sameWith find,
    numClasses := UF.numClasses }

/-- The prototype's own `union`/`same`. -/
def protoOps : Ops UF :=
  { create := UF.mk', unionB := UF.union, same := UF.same, numClasses := UF.numClasses }
def halfOps : Ops UF := opsWith UF.findHalf
def splitOps : Ops UF := opsWith UF.findSplit
def fullOps : Ops UF := opsWith UF.findFull

/-! ## Halving with `ByteArray` ranks, and with union by size -/

/-- Path halving on a parent array. -/
partial def halve (parent : Array Nat) (i : Nat) : Array Nat × Nat :=
  let p := parent[i]!
  if p == i then (parent, i) else
  let gp := parent[p]!
  halve (parent.set! i gp) gp

structure UFB where
  parent : Array Nat
  rank : ByteArray
  numClasses : Nat

def UFB.find : UFB → Nat → UFB × Nat
  | ⟨parent, rank, k⟩, i => let (parent, r) := halve parent i; (⟨parent, rank, k⟩, r)

def UFB.union (uf : UFB) (i j : Nat) : UFB × Bool :=
  let (uf, ri) := uf.find i
  let (uf, rj) := uf.find j
  if ri == rj then (uf, false) else
  let (ki, kj) := (uf.rank.get! ri, uf.rank.get! rj)
  let k := uf.numClasses - 1
  if ki < kj then ({ uf with parent := uf.parent.set! ri rj, numClasses := k }, true)
  else if kj < ki then ({ uf with parent := uf.parent.set! rj ri, numClasses := k }, true)
  else ({ uf with parent := uf.parent.set! rj ri, rank := uf.rank.set! ri (ki + 1),
                  numClasses := k }, true)

def bytesOps : Ops UFB where
  create n := ⟨Array.range n, ⟨Array.replicate n 0⟩, n⟩
  unionB := UFB.union
  same uf i j := let (uf, ri) := uf.find i; let (uf, rj) := uf.find j; (uf, ri == rj)
  numClasses := UFB.numClasses

structure UFS where
  parent : Array Nat
  size : Array Nat
  numClasses : Nat

def UFS.find : UFS → Nat → UFS × Nat
  | ⟨parent, size, k⟩, i => let (parent, r) := halve parent i; (⟨parent, size, k⟩, r)

def UFS.union (uf : UFS) (i j : Nat) : UFS × Bool :=
  let (uf, ri) := uf.find i
  let (uf, rj) := uf.find j
  if ri == rj then (uf, false) else
  let (si, sj) := (uf.size[ri]!, uf.size[rj]!)
  let (small, big) := if si < sj then (ri, rj) else (rj, ri)
  ({ uf with parent := uf.parent.set! small big, size := uf.size.set! big (si + sj),
             numClasses := uf.numClasses - 1 }, true)

def sizeOps : Ops UFS where
  create n := ⟨Array.range n, Array.replicate n 1, n⟩
  unionB := UFS.union
  same uf i j := let (uf, ri) := uf.find i; let (uf, rj) := uf.find j; (uf, ri == rj)
  numClasses := UFS.numClasses

/-! ## Batteries -/

def batteriesMk (n : Nat) : Batteries.UnionFind :=
  n.fold (fun _ _ u => u.push) (Batteries.UnionFind.mkEmpty n)

def batteriesNumClasses (u : Batteries.UnionFind) : Nat :=
  (List.range u.size).countP fun i => u.rootD i == i

def batteriesOps : Ops Batteries.UnionFind where
  create := batteriesMk
  -- `union!` returns no `Bool`: check first, as a user would.
  unionB u i j := let (u, e) := u.checkEquiv! i j; if e then (u, false) else (u.union! i j, true)
  union := Batteries.UnionFind.union!
  same := Batteries.UnionFind.checkEquiv!
  numClasses := batteriesNumClasses

end LeanUnionFindBench
