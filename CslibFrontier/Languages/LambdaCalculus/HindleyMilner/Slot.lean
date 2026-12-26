/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Pool
public import Mathlib.Logic.Equiv.Basic

/-!
# A fixed address for the root of a polymorphic instance

A use has room for `b+1` entries and always refers to entry zero. Put the
root there by exchanging two addresses, including all incoming references.
The caller's scoped rows can then be resolved before any signature is
available. The initial slot with no arrows admits every monotype.

## Main results

* `Slot.save_iff` preserves every root instance of a signature that fits.
* `Slot.save_edges` specifies the stored descriptors, including the root swap.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

/-- A graph rooted at zero in a block with one root and `b` other rows. -/
structure Slot (b : ℕ) where
  /-- Ordered child addresses. Leaves carry no descriptor. -/
  edges : Arrows (b + 1)

namespace Slot

variable {Base : Type u} {X : Type v} {a : Mono Base X} {b : ℕ}

/-- Read the slot as a signature. -/
@[expose] def signature (s : Slot b) : Signature := ⟨b + 1, 0, s.edges⟩

/-- Initial state for unresolved calls. -/
@[expose] def blank (b : ℕ) : Slot b := ⟨fun _ => none⟩

theorem blank_admits (b : ℕ) (a : Mono Base X) : (blank b).signature.Admits a :=
  ⟨fun _ => a, fun _ _ _ h => (by cases h), rfl⟩

/-- Move the root to the address expected by the caller. -/
def reroot (r : Fin (b + 1)) (edges : Arrows (b + 1)) : Slot b where
  edges i := (edges ((Equiv.swap r 0).symm i)).map (Prod.map (Equiv.swap r 0) (Equiv.swap r 0))

theorem reroot_edges (r i : Fin (b + 1)) (edges : Arrows (b + 1)) :
    (reroot r edges).edges (Equiv.swap r 0 i) =
      (edges i).map (Prod.map (Equiv.swap r 0) (Equiv.swap r 0)) := by
  simp only [reroot, Equiv.symm_apply_apply]

theorem reroot_iff (r : Fin (b + 1)) (edges : Arrows (b + 1)) :
    (reroot r edges).signature.Admits a ↔
      (⟨b + 1, r, edges⟩ : Signature).Admits a := by
  have root : Equiv.swap r 0 r = 0 := by simp
  simp only [Signature.Admits, signature]
  constructor
  · rintro ⟨τ, ok, val⟩
    refine ⟨τ ∘ Equiv.swap r 0, fun i j k h => ?_, ?_⟩
    · apply ok
      rw [reroot_edges, h]
      rfl
    · rw [Function.comp_apply, root]
      exact val
  · rintro ⟨τ, ok, val⟩
    refine ⟨τ ∘ (Equiv.swap r 0).symm, ?_, ?_⟩
    · intro i j k h
      obtain ⟨x, rfl⟩ := (Equiv.swap r 0).surjective i
      rw [reroot_edges, Option.map_eq_some_iff] at h
      obtain ⟨⟨y, z⟩, edge, eq⟩ := h
      cases eq
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using! ok x y z edge
    · dsimp only [Function.comp_apply]
      simpa only [Equiv.symm_swap, Equiv.swap_apply_right] using! val

/-- Store a signature that fits, padding unused rows and moving its root to zero. -/
def save (s : Signature) (fits : s.size ≤ b + 1) : Slot b :=
  let t := s.pad fits
  reroot t.root t.edges

theorem save_iff {s : Signature} (fits : s.size ≤ b + 1) :
    (save s fits).signature.Admits a ↔ s.Admits a :=
  (reroot_iff (b := b) (s.pad fits).root (s.pad fits).edges).trans
    (Signature.pad_admits_iff fits)

theorem save_edges {s : Signature} (fits : s.size ≤ b + 1) (i : Fin (b + 1)) :
    (save s fits).edges i =
      let swap := Equiv.swap (s.root.castLE fits) 0
      ((s.pad fits).edges (swap i)).map (Prod.map swap swap) := by
  simp only [save, reroot, Equiv.symm_swap, Signature.pad]

end Slot

end Cslib.LambdaCalculus.HindleyMilner
