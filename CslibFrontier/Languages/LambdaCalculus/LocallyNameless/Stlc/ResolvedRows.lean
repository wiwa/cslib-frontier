/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ArrayCompiler
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.TypeSlotPosition

/-!
# Resolving a fragment into designated rows

Given enough distinct row indices and one owner per enclosing binder,
fill the designated rows in preorder. The construction leaves all other
rows unchanged. It needs a well-scoped input and no typing witness.

## Main results

* `ResolvedLayout.resolve` fills the rows using the supplied list of indices.
* `ResolvedLayout.resolve_spec` verifies the returned layout.
* `ResolvedLayout.preorder_length` counts the source rows of any layout.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped

universe u

variable {Var : Type u} {n : ℕ} {t : Term Var} {rows : Fin n → ScopedRow n}
  {scope : List (Fin n)} {root : Fin n}

namespace ResolvedLayout

/-- Every source occurrence contributes one row in preorder. -/
theorem preorder_length (source : ResolvedLayout rows scope root t) :
    source.preorder.length = Term.nodeCount t := by
  induction source <;> simp [preorder, Term.nodeCount, *]

/-- In consecutive preorder rows, a slot has its computed port number. -/
theorem ports_position {start : ℕ} (src : ResolvedLayout rows scope root t)
    (pre : src.preorder.map Fin.val = List.range' start t.nodeCount) (s : TypeSlot t) :
    (src.ports s).val = TypeSlot.position start s := by
  induction src generalizing start with
  | bound =>
    simp only [ResolvedLayout.preorder, Term.nodeCount, List.map_cons, List.map_nil,
      List.range'_succ, List.range'_zero, List.cons.injEq] at pre
    cases s
    simp [ResolvedLayout.ports, pre, TypeSlot.position]
  | abs _ body ih =>
    simp only [ResolvedLayout.preorder, Term.nodeCount, List.map_cons, List.range'_succ,
      List.cons.injEq] at pre
    cases s with
    | result | binder => simp [ResolvedLayout.ports, pre.1, TypeSlot.position]
    | body s => exact ih pre.2 s
  | app _ fn arg left right =>
    simp only [ResolvedLayout.preorder, Term.nodeCount, List.map_cons, List.range'_succ,
      List.cons.injEq, List.map_append] at pre
    cases s with
    | result => simp [ResolvedLayout.ports, pre.1, TypeSlot.position]
    | function s =>
      rw [← List.range'_append_1] at pre
      exact left (List.append_inj_left pre.2 (by simp [fn.preorder_length])) s
    | argument s =>
      rw [← List.range'_append_1] at pre
      exact right (List.append_inj_right pre.2 (by simp [fn.preorder_length])) s

/-- The layout resolves every occurrence to a binder, leaving no free names. -/
theorem no_free [DecidableEq Var] (source : ResolvedLayout rows scope root t) :
    t.fv = ∅ := by
  induction source <;> simp_all

/-- Replacing rows outside a traversal preserves the source layout and its preorder. -/
theorem replace {other : Fin n → ScopedRow n}
    (source : ResolvedLayout rows scope root t)
    (same : ∀ i ∈ source.preorder, other i = rows i) :
    ∃ fresh : ResolvedLayout other scope root t, fresh.preorder = source.preorder := by
  induction source with
  | bound lookup eq =>
    exact ⟨.bound lookup ((same _ (by simp [preorder])).trans eq), rfl⟩
  | abs eq _ ih =>
    obtain ⟨body, h⟩ := ih (fun i hi => same i (by simp [preorder, hi]))
    refine ⟨.abs ((same _ (by simp [preorder])).trans eq) body, ?_⟩
    simp only [preorder, h]
  | app eq _ _ left right =>
    obtain ⟨f, hf⟩ := left (fun i hi => same i (by simp [preorder, hi]))
    obtain ⟨a, ha⟩ := right (fun i hi => same i (by simp [preorder, hi]))
    refine ⟨.app ((same _ (by simp [preorder])).trans eq) f a, ?_⟩
    simp only [preorder, hf, ha]

/-- The suffix of syntax rows and the prefix of input rows cover the table. -/
theorem split_rows (c l : ℕ) :
    let first := (List.finRange c).map (Fin.castLEEmb (Nat.le_add_right c l))
    let last := List.ofFn (Fin.natAdd c : Fin l → Fin (c + l))
    (last ++ first).Perm (List.finRange (c + l)) := by
  rw [← List.ofFn_id (c + l), List.ofFn_add]
  dsimp only [id_eq]
  rw [List.ofFn_eq_map (f := fun i : Fin c => i.castLE (Nat.le_add_right c l))]
  exact List.perm_append_comm

/-- A solver input with a designated result row. -/
structure Input (n : ℕ) where
  /-- Array of the type and term rows. -/
  rows : Fin n → ScopedRow n
  /-- The row of the term's root. -/
  root : Fin n

private abbrev Rows (n : ℕ) := Vector (ScopedRow n) n

/-- Consume one address per node. Returning the unused addresses lets the
argument start exactly where the function stopped, without counting nodes. -/
private def fill (scope : List (Fin n)) :
    Term Var → List (Fin n) → Rows n → Option (Rows n × Fin n × List (Fin n))
  | .bvar i, r :: rest, rows => do
    let owner ← scope[i]?
    return (rows.set r (.bound owner), r, rest)
  | .abs body, r :: rest, rows => do
    let (table, i, tail) ← fill (r :: scope) body rest rows
    return (table.set r (.abs i), r, tail)
  | .app f a, r :: rest, rows => do
    let (first, i, mid) ← fill scope f rest rows
    let (last, j, tail) ← fill scope a mid first
    return (last.set r (.app i j), r, tail)
  | _, _, _ => none

private theorem other_row {rows : Rows n} {r i : Fin n} {v : ScopedRow n} (h : i ≠ r) :
    (rows.set r v).get i = rows.get i :=
  Vector.getElem_set_ne r.isLt i.isLt (Fin.val_ne_of_ne h.symm)

private theorem fill_spec [DecidableEq Var] (free : t.fv = ∅) (closedAt : t.LcAt scope.length)
    (places : List (Fin n)) (unique : places.Nodup) (size : places.length = Term.nodeCount t)
    (tail : List (Fin n)) (initial : Rows n) :
    ∃ (out : Rows n) (root : Fin n) (view : ResolvedLayout out.get scope root t),
      fill scope t (places ++ tail) initial = some (out, root, tail) ∧
        view.preorder = places ∧ ∀ i ∉ places, out.get i = initial.get i := by
  induction t generalizing scope places tail initial with
  | fvar x => simp at free
  | bvar i =>
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp size
    have hi : i < scope.length := by simpa using closedAt
    let out := initial.set r (.bound scope[i])
    refine ⟨out, r, .bound (List.getElem?_eq_getElem hi) (Vector.getElem_set_self r.isLt),
      by simp [fill, List.getElem?_eq_getElem hi, out], rfl, ?_⟩
    exact fun j hj => other_row (by simpa using hj)
  | abs body ih =>
    obtain ⟨r, rest, rfl, length⟩ := List.length_eq_succ_iff.mp size
    obtain ⟨outside, distinct⟩ := List.nodup_cons.mp unique
    obtain ⟨table, child, view, ran, pre, keep⟩ := ih (scope := r :: scope) free closedAt rest
      distinct length tail initial
    let out := table.set r (.abs child)
    obtain ⟨updated, eq⟩ := replace (other := out.get) view (fun j hj =>
      other_row (fun h : j = r => outside (h ▸ pre ▸ hj)))
    refine ⟨out, r, .abs (Vector.getElem_set_self r.isLt) updated,
      by simp [fill, ran, out], by rw [preorder, eq, pre], ?_⟩
    intro j hj
    simp only [List.mem_cons, not_or] at hj
    exact (other_row hj.1).trans (keep j hj.2)
  | app f a ihf iha =>
    obtain ⟨r, rest, rfl, length⟩ := List.length_eq_succ_iff.mp size
    obtain ⟨outside, distinct⟩ := List.nodup_cons.mp unique
    let left := rest.take (Term.nodeCount f)
    let right := rest.drop (Term.nodeCount f)
    have split : left ++ right = rest := List.take_append_drop _ _
    rw [← split] at distinct
    obtain ⟨ul, ur, apart⟩ := List.nodup_append'.mp distinct
    simp only [Term.fv, Finset.union_eq_empty] at free
    simp only [Term.LcAt, Bool.and_eq_true] at closedAt
    obtain ⟨first, i, vf, ranF, pf, kf⟩ := ihf free.1 closedAt.1 left ul
      (List.length_take_of_le (by omega)) (right ++ tail) initial
    obtain ⟨last, j, va, ranA, pa, ka⟩ := iha free.2 closedAt.2 right ur
      (by simp [right, length]) tail first
    let out := last.set r (.app i j)
    have stable {x} (hx : x ∈ rest) : out.get x = last.get x :=
      other_row (fun h : x = r => outside (h ▸ hx))
    rw [← split] at stable
    obtain ⟨fn, hf⟩ := replace (other := out.get) vf (by
      rw [pf]
      exact fun x hx => (stable (List.mem_append_left _ hx)).trans
        (ka x (List.disjoint_left.mp apart hx)))
    obtain ⟨arg, ha⟩ := replace (other := out.get) va (by
      rw [pa]
      exact fun x hx => stable (List.mem_append_right _ hx))
    refine ⟨out, r, .app (Vector.getElem_set_self r.isLt) fn arg, ?_,
      by rw [preorder, hf, ha, pf, pa, split], ?_⟩
    · rw [← List.append_assoc, split] at ranF
      simp [fill, ranF, ranA, out]
    intro x hx
    rw [← split, List.mem_cons, List.mem_append, not_or, not_or] at hx
    exact (other_row hx.1).trans ((ka x hx.2.2).trans (kf x hx.2.1))

/-- Fill the designated rows in preorder. Return the root and the updated
table, or fail if the indices cannot be resolved. No type information is used. -/
def resolve (scope : List (Fin n)) (t : Term Var) (places : List (Fin n))
    (initial : Fin n → ScopedRow n) : Option (Input n) := do
  let (out, root, _) ← fill scope t places (Vector.ofFn initial)
  return ⟨out.get, root⟩

/-- The resolver succeeds on any well-scoped fragment with enough distinct
row indices and preserves the table at all other addresses. -/
theorem resolve_spec [DecidableEq Var] (free : t.fv = ∅) (closedAt : t.LcAt scope.length)
    (places : List (Fin n)) (unique : places.Nodup) (size : places.length = Term.nodeCount t)
    (initial : Fin n → ScopedRow n) :
    ∃ (out : Fin n → ScopedRow n) (root : Fin n) (view : ResolvedLayout out scope root t),
      resolve scope t places initial = some ⟨out, root⟩ ∧
        view.preorder = places ∧ ∀ i ∉ places, out i = initial i := by
  obtain ⟨out, root, view, ran, pre, keep⟩ := fill_spec free closedAt places unique size []
    (Vector.ofFn initial)
  rw [List.append_nil] at ran
  exact ⟨_, root, view, by simp [resolve, ran], pre,
    fun i hi => (keep i hi).trans (Vector.getElem_ofFn i.isLt)⟩

end ResolvedLayout

end Cslib.LambdaCalculus.LocallyNameless.Stlc
