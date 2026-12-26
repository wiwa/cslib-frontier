/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Signature
import CslibFrontier.Algorithms.Reachability.WorklistBFS

/-!
# Retaining only the reachable part of a signature

Follow ordered arrow descriptors with the worklist search, starting at the
root. Retain the marked entries in their original order and redirect both
child indices. The characterization of instances uses only local equations.

## Main results

* `visible_iff` identifies precisely the addresses retained.
* `trim_admits_iff` preserves the root instances of a generically valued table.
* `origin_edges` and `reachable_iff` identify the compact rows and their edges.
* `trim_size_le` bounds the compact table by the size of the original.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

namespace Signature

universe u v

variable (s : Signature)

/-- Start at the requested root. Both children become reachable together. -/
inductive Reachable : Fin s.size → Prop
  /-- The queried root. -/
  | root : Reachable s.root
  /-- Both children of a reachable arrow must be retained. -/
  | child {i j k c} : Reachable i → s.edges i = some (j, k) →
      c = j ∨ c = k → Reachable c

private def children (i : Fin s.size) : List (Fin s.size) :=
  match s.edges i with
  | none => []
  | some (j, k) => [j, k]

/-- One bit per descriptor. A worklist follows each reachable arrow once,
including in graphs with cycles or shared children. -/
def mask : Vector Bool s.size :=
  let seen := Reachability.worklistBFS s.children s.size [s.root] [s.root]
  Vector.ofFn fun i => seen.contains i

theorem mask_iff (i : Fin s.size) : s.mask.get i ↔ s.Reachable i := by
  change s.mask[i.val] = true ↔ _
  rw [mask, Vector.getElem_ofFn, List.contains_iff_mem]
  refine Iff.trans (b := Relation.ReflTransGen (fun x y => y ∈ s.children x) s.root i) ?_ ?_
  · simpa using Reachability.mem_worklistBFS_iff s.children [s.root]
      (fuel := s.size) (by simp) i
  constructor
  · intro h
    induction h with
    | refl => exact .root
    | tail _ edge ih =>
      simp only [children] at edge
      split at edge
      · contradiction
      · exact .child ih (by assumption) (by simpa using edge)
  · intro h
    induction h with
    | root => exact .refl
    | child _ eq member ih => exact ih.tail (by simpa [children, eq] using member)

/-- Preserve original order. The compact address is the number of earlier marks. -/
@[expose] def visible := (List.finRange s.size).filter s.mask.get

theorem visible_iff (i : Fin s.size) : i ∈ s.visible ↔ s.Reachable i := by
  simp [visible, mask_iff]

theorem visible_nodup : s.visible.Nodup :=
  (List.nodup_finRange _).filter _

private theorem kept : s.root ∈ s.visible := (s.visible_iff _).mpr .root

private def index (xs : List (Fin s.size)) (root : s.root ∈ xs)
    (i : Fin s.size) : Fin xs.length :=
  if h : i ∈ xs then ⟨xs.idxOf i, List.idxOf_lt_length_iff.mpr h⟩
  else ⟨xs.idxOf s.root, List.idxOf_lt_length_iff.mpr root⟩

private abbrev renumber := s.index s.visible s.kept

private theorem back (i : Fin s.size) (hi : s.Reachable i) :
    s.visible.get (s.renumber i) = i := by
  rw [renumber, index, dite_eq_left ((s.visible_iff _).mpr hi)]
  exact List.idxOf_get _

/-- Store just the reachable descriptors, with both children reindexed. -/
def trim : Signature :=
  let xs := s.visible
  let addr := s.index xs s.kept
  let data := Array.ofFn fun i => (s.edges (xs.get i)).map (Prod.map addr addr)
  ⟨xs.length, addr s.root, fun i => data[i.val]'(by simp [data])⟩

theorem trim_size_eq : s.trim.size = s.visible.length := by unfold trim; rfl

/-- The embedding of the compact table into its original descriptors. -/
def origin : Fin s.trim.size ↪ Fin s.size :=
  ⟨s.visible.get, fun _ _ => s.visible_nodup.get_inj_iff.mp⟩

theorem origin_get (j : Fin s.trim.size) : s.origin j =
    s.visible.get (j.cast s.trim_size_eq) := by rfl

theorem origin_root : s.origin s.trim.root = s.root := s.back _ .root

theorem origin_edges (i : Fin s.trim.size) :
    (s.trim.edges i).map (Prod.map s.origin s.origin) = s.edges (s.origin i) := by
  change (s.trim.edges i).map (Prod.map s.visible.get s.visible.get) = s.edges (s.visible.get i)
  obtain ⟨i, hi⟩ := i
  simp only [trim, Array.getElem_ofFn]
  have live := (s.visible_iff _).mp (List.get_mem _ ⟨i, hi⟩)
  cases eq : s.edges (s.visible.get ⟨i, hi⟩) with
  | none => rfl
  | some pair =>
    obtain ⟨a, b⟩ := pair
    exact congrArg some (Prod.ext (s.back a (.child live eq (.inl rfl)))
      (s.back b (.child live eq (.inr rfl))))

theorem reachable_iff (i : Fin s.size) : s.Reachable i ↔ ∃ j, s.origin j = i := by
  refine ⟨fun h => ⟨s.renumber i, s.back i h⟩, ?_⟩
  rintro ⟨j, rfl⟩
  exact (s.visible_iff _).mp (List.get_mem _ j)

theorem trim_size_le : s.trim.size ≤ s.size := by
  simpa only [List.length_finRange] using! s.visible_nodup.length_le_of_subset
    (l₂ := List.finRange s.size) (fun _ _ => List.mem_finRange _)

variable {s} {Base : Type u} {X : Type v}

/-- Restrict the generic valuation to the compact graph and rename its
leaves. Factoring a compact solution through it extends the solution at the
root to the whole table, including any unreachable descriptors. -/
theorem trim_admits_iff {τ : Fin s.size → Mono Base (Fin s.size)}
    (h : s.edges.Generic τ) {a : Mono Base X} : s.trim.Admits a ↔ s.Admits a := by
  constructor
  · rintro ⟨σ, valid, eq⟩
    let rename (i : Fin s.size) : Mono Base (Fin s.trim.size) := unknown (s.renumber i)
    have compact : s.trim.edges.Generic (fun i => (τ (s.origin i)).subst rename) := by
      constructor
      · intro i j k edge
        exact h.1.subst rename _ _ _ (by rw [← s.origin_edges, edge]; rfl)
      · intro i leaf
        have back : s.renumber (s.origin i) = i :=
          s.origin.injective (s.back _ ((s.reachable_iff _).mpr ⟨i, rfl⟩))
        have src := h.2 (s.origin i) (by rw [← s.origin_edges, leaf]; rfl)
        exact (congrArg (Ty.subst rename) src).trans (congrArg unknown back)
    have fact := compact.factor valid s.trim.root
    rw [s.origin_root, Ty.subst_subst] at fact
    exact (admits_iff h).mpr ⟨_, fact.trans eq⟩
  · rintro ⟨σ, valid, rfl⟩
    refine ⟨σ ∘ s.origin, ?_, congrArg σ s.origin_root⟩
    intro i j k eq
    exact valid _ _ _ (by rw [← s.origin_edges, eq]; rfl)

end Signature

end Cslib.LambdaCalculus.HindleyMilner
