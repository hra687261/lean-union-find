import LeanUnionFind.Basic

/-! # The union-find is correct

`uf.rep x` is the representative of `x` (the root of the tree representing its class).
Two nodes are equivalent, `uf.Equiv x y`, when they have the same representative.

## What is proved

* `equiv_init`: `init n` starts with each node alone in its class.
* `equiv_push`, `equiv_push_new`: `push` adds a node alone in its class, and changes no other class.
* `find_snd`, `rep_find`: `find` returns the representative of `i`, and changes no representative.
* `same_snd`, `rep_same`: `same` decides `Equiv`, and changes no representative.
* `equiv_union`: `union i j` merges the classes of `i` and `j`, and nothing else.
* `union_snd`: `union` returns `true` iff `i` and `j` weren't equivalent.
* `linkGetSubst_isSubst`, `linkGetSubst_snd`: `linkGetSubst` substitutes one of the two roots by the
  other, and changes no other representative.
* `find!_eq`, `union!_eq`, `same!_eq`: in range, `find!`, `union!` and `same!` are `find`, `union`
  and `same`.
* `mem_classes`: `classes` contains the class of each node, and nothing else.
* `UF.numClasses_eq` (a field of `UF`): `numClasses` is the number of roots. `classes_length`: it's also
  the length of `classes`.
-/

namespace LeanUnionFind.UF

/-! ## Definitions -/

/-- The representative of `x`. Defined for every `x`, so that statements need no range proofs:
    a number that isn't a node represents itself. -/
def rep (uf : UF) (x : Nat) : Nat :=
  if h : x < uf.size then uf.root x h else x

/-- `x` and `y` are equivalent (i.e. they are in the same class). -/
def Equiv (uf : UF) (x y : Nat) : Prop := uf.rep x = uf.rep y

theorem equiv_equivalence (uf : UF) : Equivalence uf.Equiv :=
  ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-! ## Representatives -/

variable {uf uf' : UF} {i j x y a b root₁ root₂ : Nat}

theorem rep_eq_root (h : x < uf.size) : uf.rep x = uf.root x h := by
  simp [rep, h]

/-- A number that isn't a node is its own representative. -/
theorem rep_outside (h : uf.size ≤ x) : uf.rep x = x := by
  simp [rep, Nat.not_lt.2 h]

/-- A root is its own representative. -/
theorem rep_of_isRoot (h : uf.IsRoot x) : uf.rep x = x := by
  rw [rep_eq_root h.lt, root]
  simp [h.parent_eq]

/-- A node and its parent have the same representative. -/
theorem rep_parent (h : x < uf.size) : uf.rep uf.parent[x] = uf.rep x := by
  by_cases hp : uf.parent[x] = x
  · rw [hp]
  · rw [rep_eq_root h, rep_eq_root (uf.wf.parent_valid x h), root.eq_def uf x]
    simp [hp]

/-- The representative of a node is a root. -/
theorem rep_isRoot (h : x < uf.size) : uf.IsRoot (uf.rep x) := by
  rw [rep_eq_root h]
  fun_induction root uf x h with
  | case1 x h p hp => exact ⟨h, hp⟩
  | case2 x h p hp ih => exact ih

theorem rep_lt (h : x < uf.size) : uf.rep x < uf.size := (rep_isRoot h).lt

/-- A structure with nodes has classes. -/
theorem numClasses_pos (h : 0 < uf.size) : 0 < uf.numClasses := by
  have ⟨lt, eq⟩ := rep_isRoot h
  rw [uf.numClasses_eq, numRoots, List.countP_pos_iff]
  exact ⟨uf.rep 0, by simpa using lt, by grind⟩

theorem rep_rep : uf.rep (uf.rep x) = uf.rep x := by
  by_cases h : x < uf.size
  · exact rep_of_isRoot (rep_isRoot h)
  · rw [rep_outside (x := x) (by omega), rep_outside (by omega)]

/-- `rep` is the only function that fixes the roots and gives a node and its parent the same
    value. So to find `rep` after an update, guess it and check these properties. -/
theorem rep_unique (f : Nat → Nat)
    (outside : ∀ x, uf.size ≤ x → f x = x)
    (roots : ∀ x, uf.IsRoot x → f x = x)
    (parents : ∀ x (h : x < uf.size), f uf.parent[x] = f x) : uf.rep x = f x := by
  by_cases h : x < uf.size
  · rw [rep_eq_root h]
    fun_induction root uf x h with
    | case1 x h p hp => exact (roots x ⟨h, hp⟩).symm
    | case2 x h p hp ih => exact ih.trans (parents x h)
  · rw [rep_outside (by omega), outside x (by omega)]

@[grind =] theorem init_size {n : Nat} : (init n).size = n := by
  simp [init, size]

@[grind =] theorem empty_size : empty.size = 0 := init_size

/-- A number that isn't a node is only equivalent to itself. -/
theorem equiv_outside (h : uf.size ≤ x) : uf.Equiv x y ↔ x = y := by
  simp only [Equiv, rep_outside h]
  by_cases hy : y < uf.size
  · have := rep_lt hy
    grind
  · rw [rep_outside (by omega)]

/-- In a new structure, each node is alone in its class. -/
theorem equiv_init {n : Nat} : (init n).Equiv x y ↔ x = y := by
  have alone (z : Nat) : (init n).rep z = z :=
    rep_unique id (fun _ _ => rfl) (fun _ _ => rfl) (by simp [init])
  simp [Equiv, alone]

/-! ## `push` -/

@[grind =] theorem push_size : uf.push.1.size = uf.size + 1 := by
  simp [push, size]

/-- `push` returns the new node. -/
@[grind =] theorem push_snd : uf.push.2 = uf.size := rfl

theorem push_numClasses : uf.push.1.numClasses = uf.numClasses + 1 := rfl

/-- `push` changes no representative. The new node represents itself, as it did before being
    a node (see `rep`). -/
theorem rep_push : uf.push.1.rep x = uf.rep x := by
  apply rep_unique
  · intro x hx
    exact rep_outside (by grind)
  · intro x ⟨hx, eq⟩
    by_cases h : x < uf.size
    · exact rep_of_isRoot ⟨h, by grind [push]⟩
    · exact rep_outside (by omega)
  · intro x hx
    have := @rep_parent uf x
    grind [push]

/-- `push` changes no class. -/
theorem equiv_push : uf.push.1.Equiv x y ↔ uf.Equiv x y := by
  simp [Equiv, rep_push]

/-- The new node is alone in its class. -/
theorem equiv_push_new : uf.push.1.Equiv uf.push.2 x ↔ x = uf.push.2 := by
  rw [push_snd, equiv_push, Equiv, rep_outside (Nat.le_refl _)]
  by_cases h : x < uf.size
  · have := (rep_isRoot h).lt
    omega
  · rw [rep_outside (by omega)]
    omega

/-! ## `find` -/

/-- Linking a node to its grandparent changes no representative. -/
theorem rep_halve (h : i < uf.size) (hp : uf.parent[i] < uf.size)
    (hne : uf.parent[i] ≠ i)
    (h' : uf'.parent = uf.parent.set! i uf.parent[uf.parent[i]]) : uf'.rep x = uf.rep x := by
  have := uf.wf.grandparent_ne h hne
  apply rep_unique
  · intro x hx
    exact rep_outside (by grind)
  · intro x ⟨hx, eq⟩
    exact rep_of_isRoot ⟨by grind, by grind⟩
  · intro x hx
    have := rep_parent h
    have := rep_parent hp
    have := @rep_parent uf x
    grind

/-- `find` changes no representative. -/
theorem rep_find (h : i < uf.size) : (uf.find i h).1.rep x = uf.rep x := by
  fun_induction find uf i h with
  | case1 => rfl
  | case2 uf i h p hp hpar gp uf' ih => exact ih.trans (rep_halve h hpar hp rfl)

/-- `find` returns the representative. -/
theorem find_snd (h : i < uf.size) : (uf.find i h).2 = uf.rep i := by
  fun_induction find uf i h with
  | case1 uf i h p hp => exact hp.trans (rep_of_isRoot ⟨h, hp⟩).symm
  | case2 uf i h p hp hpar gp uf' ih =>
    rw [ih, rep_halve h hpar hp rfl, rep_parent hpar, rep_parent h]

/-- `find` returns a node. -/
theorem find_snd_lt (h : i < uf.size) : (uf.find i h).2 < uf.size :=
  find_snd h ▸ rep_lt h

grind_pattern find_snd_lt => (uf.find i h).2

theorem find_numClasses (h : i < uf.size) : (uf.find i h).1.numClasses = uf.numClasses := by
  fun_induction find uf i h with
  | case1 => rfl
  | case2 uf i h p hp hpar gp uf' ih => exact ih

/-- `find` changes no class. -/
theorem equiv_find (h : i < uf.size) : (uf.find i h).1.Equiv x y ↔ uf.Equiv x y := by
  simp [Equiv, rep_find]

/-! ## `same` -/

variable (hi : i < uf.size) (hj : j < uf.size)

@[grind =] theorem same_size : (uf.same i j hi hj).1.size = uf.size := by
  simp [same, find_size]

theorem same_numClasses : (uf.same i j hi hj).1.numClasses = uf.numClasses := by
  simp [same, find_numClasses]

/-- `same` changes no representative. -/
theorem rep_same : (uf.same i j hi hj).1.rep x = uf.rep x := by
  simp [same, rep_find]

/-- `same` changes no class. -/
theorem equiv_same : (uf.same i j hi hj).1.Equiv x y ↔ uf.Equiv x y := by
  simp [same, equiv_find]

/-- `same` decides whether `i` and `j` are equivalent. -/
theorem same_snd : (uf.same i j hi hj).2 = true ↔ uf.Equiv i j := by
  simp [same, find_snd, rep_find, Equiv]

/-! ## `union` -/

/-- Linking a root `a` to another root `b` gives `b` as the representative of the whole class
    of `a`, and changes no other. -/
theorem rep_set_root (ha : uf.IsRoot a) (hb : uf.IsRoot b) (hne : a ≠ b)
    (h' : uf'.parent = uf.parent.set! a b) :
    uf'.rep x = if uf.rep x = a then b else uf.rep x := by
  have ⟨_, _⟩ := ha
  have ⟨_, _⟩ := hb
  have := rep_of_isRoot ha
  have := rep_of_isRoot hb
  apply rep_unique (f := fun x => if uf.rep x = a then b else uf.rep x)
  · intro x hx
    have : uf.rep x = x := rep_outside (by grind)
    grind
  · intro x ⟨hx, eq⟩
    have := @rep_of_isRoot uf x
    have : uf.IsRoot x := ⟨by grind, by grind⟩
    grind
  · intro x hx
    have := @rep_parent uf x
    grind

theorem link_numClasses (hroot₁ : uf.IsRoot root₁) (hroot₂ : uf.IsRoot root₂)
    (hne : root₁ ≠ root₂) :
    (uf.link root₁ root₂ hroot₁ hroot₂ hne).numClasses = uf.numClasses - 1 := by
  fun_cases link uf root₁ root₂ hroot₁ hroot₂ hne <;> rfl

theorem link_numClasses_lt (hroot₁ : uf.IsRoot root₁) (hroot₂ : uf.IsRoot root₂)
    (hne : root₁ ≠ root₂) :
    (uf.link root₁ root₂ hroot₁ hroot₂ hne).numClasses < uf.numClasses := by
  have := numClasses_pos (Nat.zero_lt_of_lt hroot₁.lt)
  rw [link_numClasses]
  omega

/-- `link root₁ root₂` merges the classes of `root₁` and `root₂`, and nothing else. -/
theorem equiv_link (hroot₁ : uf.IsRoot root₁) (hroot₂ : uf.IsRoot root₂)
    (hne : root₁ ≠ root₂) :
    (uf.link root₁ root₂ hroot₁ hroot₂ hne).Equiv x y ↔
      uf.Equiv x y ∨ (uf.Equiv x root₁ ∧ uf.Equiv y root₂) ∨
        (uf.Equiv x root₂ ∧ uf.Equiv y root₁) := by
  simp only [Equiv, rep_of_isRoot hroot₁, rep_of_isRoot hroot₂]
  rcases link_parent hroot₁ hroot₂ hne with h | h
  · simp only [rep_set_root hroot₁ hroot₂ hne h]; grind
  · simp only [rep_set_root hroot₂ hroot₁ hne.symm h]; grind

@[grind =] theorem union_size : (uf.union i j hi hj).1.size = uf.size := by
  simp only [union]
  split <;> simp [link_size, find_size]

/-- The number of classes decreases by one when `union` merges two classes. -/
theorem union_numClasses : (uf.union i j hi hj).1.numClasses =
    if (uf.union i j hi hj).2 then uf.numClasses - 1 else uf.numClasses := by
  simp only [union]
  split <;> simp [link_numClasses, find_numClasses]

/-- `union` returns `true` iff `i` and `j` weren't equivalent. -/
theorem union_snd : (uf.union i j hi hj).2 = true ↔ ¬ uf.Equiv i j := by
  simp only [union, find_snd, rep_find, Equiv]
  split <;> simp_all

/-- `union i j` merges the classes of `i` and `j`, and nothing else. -/
theorem equiv_union : (uf.union i j hi hj).1.Equiv x y ↔
    uf.Equiv x y ∨ (uf.Equiv x i ∧ uf.Equiv y j) ∨ (uf.Equiv x j ∧ uf.Equiv y i) := by
  simp only [union]
  split <;> rename_i h <;> simp only [find_snd, rep_find] at h
  · simp only [Equiv, rep_find]; grind
  · rw [equiv_link]; simp only [Equiv, find_snd, rep_find, rep_rep]

/-! ## `linkGetSubst` -/

/-- `uf'` is `uf` where the representative `old` is substituted by `new`. -/
structure IsSubst (uf uf' : UF) (old new : Nat) : Prop where
  size_eq : uf'.size = uf.size
  numClasses_lt : uf'.numClasses < uf.numClasses
  old_lt : old < uf.size
  new_lt : new < uf.size
  ne : old ≠ new
  rep_old : uf.rep old = old
  rep_new : uf.rep new = new
  rep_eq : ∀ x, uf'.rep x = if uf.rep x = old then new else uf.rep x

section
variable (hroot₁ : uf.IsRoot root₁) (hroot₂ : uf.IsRoot root₂) (hne : root₁ ≠ root₂)

/-- `linkGetSubst` gives the same structure as `link`. -/
theorem linkGetSubst_fst : (uf.linkGetSubst root₁ root₂ hroot₁ hroot₂ hne).1 =
    uf.link root₁ root₂ hroot₁ hroot₂ hne := by
  simp only [linkGetSubst]
  split <;> rfl

/-- `linkGetSubst` substitutes the first root it returns by the second one, and changes no other
    representative. -/
theorem linkGetSubst_isSubst :
    have r := uf.linkGetSubst root₁ root₂ hroot₁ hroot₂ hne
    uf.IsSubst r.1 r.2.1 r.2.2 := by
  have size := link_size hroot₁ hroot₂ hne
  have lt := link_numClasses_lt hroot₁ hroot₂ hne
  have ⟨lt₁, eq₁⟩ := hroot₁
  have rep₁ := rep_of_isRoot hroot₁
  have rep₂ := rep_of_isRoot hroot₂
  simp only [linkGetSubst]
  rcases link_parent hroot₁ hroot₂ hne with h | h
  · rw [ite_eq_right (by grind)]
    exact ⟨size, lt, lt₁, hroot₂.lt, hne, rep₁, rep₂, fun _ => rep_set_root hroot₁ hroot₂ hne h⟩
  · rw [ite_eq_left (by grind)]
    exact ⟨size, lt, hroot₂.lt, lt₁, hne.symm, rep₂, rep₁,
      fun _ => rep_set_root hroot₂ hroot₁ hne.symm h⟩

/-- `linkGetSubst` returns the two roots it was given, in one order or the other. -/
theorem linkGetSubst_snd : (uf.linkGetSubst root₁ root₂ hroot₁ hroot₂ hne).2 = (root₁, root₂) ∨
    (uf.linkGetSubst root₁ root₂ hroot₁ hroot₂ hne).2 = (root₂, root₁) := by
  simp only [linkGetSubst]
  split <;> simp

variable {hroot₁ hroot₂ hne} in
/-- Both facts at once, to use after a `match h : uf.linkGetSubst ..`. -/
theorem linkGetSubst_eq {old new : Nat}
    (h : uf.linkGetSubst root₁ root₂ hroot₁ hroot₂ hne = (uf', old, new)) :
    uf.IsSubst uf' old new ∧ ((old, new) = (root₁, root₂) ∨ (old, new) = (root₂, root₁)) := by
  have subst := linkGetSubst_isSubst hroot₁ hroot₂ hne
  have snd := linkGetSubst_snd hroot₁ hroot₂ hne
  rw [h] at subst snd
  exact ⟨subst, snd⟩

end

/-! ### Linking a node just added

The new node has rank 0, and `link` keeps its first root when the ranks are equal. So when the
new node is given second, it's the one replaced. -/

section
variable {r : Nat} (hr : uf.push.1.IsRoot r) (hnew : uf.push.1.IsRoot uf.size) (hne : r ≠ uf.size)

theorem linkGetSubst_push : (uf.push.1.linkGetSubst r uf.size hr hnew hne).2 = (uf.size, r) := by
  have lt : r < uf.size := by have := hr.lt; grind
  have h : ¬ (uf.push.1.rank[r]'(uf.push.1.wf.size_eq ▸ hr.lt) <
      uf.push.1.rank[uf.size]'(uf.push.1.wf.size_eq ▸ hnew.lt)) := by
    have := uf.wf.size_eq
    simp [push, size, this]
  have hp := hr.parent_eq
  simp only [linkGetSubst]
  rw [ite_eq_left]
  simp only [link, dite_eq_right h]
  split <;> grind

/-- Linking a node just added to a root `r` keeps `r` as the representative. -/
theorem link_push_isSubst :
    uf.push.1.IsSubst (uf.push.1.link r uf.size hr hnew hne) uf.size r := by
  have subst := linkGetSubst_isSubst hr hnew hne
  simpa only [linkGetSubst_fst, linkGetSubst_push] using subst

end

/-! ## `find!`, `union!`, `same!`

In range, they are `find`, `union` and `same`, so all the theorems above apply. -/

theorem find!_eq (hi : i < uf.size) : uf.find! i = uf.find i hi := by
  simp [find!, hi]

theorem union!_eq (hi : i < uf.size) (hj : j < uf.size) : uf.union! i j = uf.union i j hi hj := by
  simp [union!, hi, hj]

theorem same!_eq (hi : i < uf.size) (hj : j < uf.size) : uf.same! i j = uf.same i j hi hj := by
  simp [same!, hi, hj]

@[grind =] theorem find!_size : (uf.find! i).1.size = uf.size := by
  unfold find!; split
  · exact find_size ..
  · rfl

@[grind =] theorem union!_size : (uf.union! i j).1.size = uf.size := by
  unfold union!; split
  · exact union_size ..
  · rfl

@[grind =] theorem same!_size : (uf.same! i j).1.size = uf.size := by
  unfold same!; split
  · exact same_size ..
  · rfl

/-! ## `classes` -/

private theorem classes_loop_size (xs : List Nat) (arr : Array (List Nat)) :
    (xs.foldl (fun b x => b.modify (uf.rep x) (x :: ·)) arr).size = arr.size := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- After the loop in `classes`, which adds each node `x` to the list of its representative,
    the list of `r` has gained exactly the nodes represented by `r`. -/
private theorem classes_loop_getElem (xs : List Nat) (arr : Array (List Nat)) (r : Nat)
    (h : r < (xs.foldl (fun b x => b.modify (uf.rep x) (x :: ·)) arr).size) (h' : r < arr.size) :
    (xs.foldl (fun b x => b.modify (uf.rep x) (x :: ·)) arr)[r] =
      (xs.filter (uf.rep · = r)).reverse ++ arr[r] := by
  induction xs generalizing arr with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by simpa using h) (by simpa using h')]
    by_cases hx : uf.rep x = r <;> simp [Array.getElem_modify, hx]

/-- `classes` groups the nodes by representative, and drops the empty groups. -/
theorem classes_eq : uf.classes = ((List.range uf.size).map fun r =>
    (List.range uf.size).filter (uf.rep · = r)).filter (!·.isEmpty) := by
  simp only [classes, Id.run, bind_pure_comp, map_pure, List.forIn'_pure_yield_eq_foldl,
    ← rep_eq_root]
  have := List.foldl_attach (l := (List.range uf.size).reverse) (b := Array.replicate uf.size [])
    (f := fun (b : Array (List Nat)) x => b.modify (uf.rep x) (x :: ·))
  rw [this]
  show List.filter _ _ = _
  congr 1
  apply List.ext_getElem
  · simp [classes_loop_size, -List.foldl_reverse]
  · intro r h₁ h₂
    simp only [Array.getElem_toList, List.getElem_map, List.getElem_range]
    rw [classes_loop_getElem _ _ _ _ (by simpa using h₂)]
    simp

/-- The lists in `classes` are exactly the classes of the nodes, each in increasing order. -/
theorem mem_classes {l : List Nat} : l ∈ uf.classes ↔
    ∃ x, x < uf.size ∧ l = (List.range uf.size).filter (uf.rep · = uf.rep x) := by
  simp only [classes_eq, List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hne⟩
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, List.mem_filter,
      List.mem_range, decide_eq_true_eq] at hne
    obtain ⟨x, hx, rfl⟩ := hne
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨_, rep_lt hx, rfl⟩, ?_⟩
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
    exact ⟨x, hx, rfl⟩

/-- There is one list per class. -/
theorem classes_length : uf.classes.length = uf.numClasses := by
  rw [classes_eq, uf.numClasses_eq, numRoots, ← List.countP_eq_length_filter, List.countP_map]
  apply List.countP_congr
  intro r hr
  have hr : r < uf.size := by simpa using hr
  have key : uf.parent[r]! = r ↔ ∃ x, x < uf.size ∧ uf.rep x = r := by
    constructor
    · intro h
      exact ⟨r, hr, rep_of_isRoot ⟨hr, by grind⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have := (rep_isRoot hx).parent_eq
      grind
  simp [key]

end LeanUnionFind.UF
