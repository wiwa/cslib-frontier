/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.JobTemplate
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import Batteries.Data.List.Scan

/-!
# Placing job templates in one input table

Reserve one consecutive interval per job. The only input to this layout
is the compiled syntax and the requested capacity. The flattened array has
exactly as many rows as the sum of the interval sizes, including all copies.

## Main results

* `RoundTable.volume_eq` separates the reserved slots from the syntax rows.
* `RoundTable.assembly` certifies the disjoint placement of any snapshot.
* `RoundTable.valid_batch` identifies each result port in the combined equations.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped ScopedRow

namespace RoundTable

variable (b : ℕ) (rs : List Region)

/-- Row count including all the space reserved for instances. -/
@[expose] def volume := ∑ j : Fin rs.length, size b (rs.get j)

theorem volume_eq :
    volume b rs = (rs.map fun r => r.reads.length).sum * (b + 1) +
      (rs.map Term.nodeCount).sum := by
  have eq : volume b rs = (rs.map (size b)).sum := by
    rw [volume, ← List.sum_ofFn]
    conv_rhs => rw [← List.ofFn_get rs, List.map_ofFn]
    rfl
  rw [eq]
  change (rs.map fun r => r.reads.length * (b + 1) + (Region.term 0 0 r).nodeCount).sum = _
  simp only [Region.term_nodeCount, List.sum_map_add, List.sum_map_mul_right]

/-- Row addresses, before and after flattening. -/
abbrev place : (Σ j : Fin rs.length, Fin (size b (rs.get j))) ≃ Fin (volume b rs) :=
  finSigmaFinEquiv

/-- Physical address of a local row. -/
@[expose] def addr (j : Fin rs.length) (i : Fin (size b (rs.get j))) :=
  place b rs ⟨j, i⟩

/-- One starting address per job, computed by a prefix sum. -/
def starts : Vector ℕ rs.length :=
  ⟨(rs.map (size b)).partialSums.dropLast.toArray, by simp [List.length_partialSums]⟩

theorem addr_val (j : Fin rs.length) (i : Fin (size b (rs.get j))) :
    (addr b rs j i).val = (starts b rs).get j + i.val := by
  unfold addr place
  erw [finSigmaFinEquiv_apply]
  have offsets : (rs.map (size b)).partialSums.dropLast =
      List.ofFn fun k : Fin rs.length =>
        ∑ u : Fin k.val, size b (rs.get (Fin.castLE k.isLt.le u)) := by
    rw [← ForMathlib.List.partialSums_dropLast_ofFn (fun j => size b (rs.get j))]
    conv_lhs => rw [← List.ofFn_get rs, List.map_ofFn]
    rfl
  change _ = (rs.map (size b)).partialSums.dropLast.toArray[j.val]'_ + i.val
  erw [List.getElem_toArray]
  simp only [offsets, List.getElem_ofFn]

theorem bound (j : Fin rs.length) :
    (starts b rs).get j + size b (rs.get j) ≤ volume b rs := by
  have pos := size_pos b (rs.get j)
  have last := (addr b rs j ⟨size b (rs.get j) - 1, by omega⟩).isLt
  rw [addr_val] at last
  simp only at last
  omega

/-- Put a job's rows in address order and relocate its references once. -/
private def chunks (blocks : ∀ j : Fin rs.length, ResolvedLayout.Input (size b (rs.get j))) :=
  let offsets := starts b rs
  List.ofFn fun j =>
    let job := blocks j
    let start := offsets.get j
    let shift (k : Fin (size b (rs.get j))) : Fin (volume b rs) :=
      ⟨start + k.val, lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (bound b rs j)⟩
    List.ofFn fun i => Assembly.relocate shift (job.rows i)

/-- Store all the rows contiguously, so looking up a row never has to
reconstruct its block or search for the job that owns it. -/
def join (blocks : ∀ j : Fin rs.length, ResolvedLayout.Input (size b (rs.get j))) :
    Vector (ScopedRow (volume b rs)) (volume b rs) :=
  ⟨(chunks b rs blocks).flatten.toArray, by
    simp only [List.size_toArray, List.length_flatten, chunks, List.map_ofFn,
      Function.comp_def, List.length_ofFn, List.sum_ofFn, volume]⟩

theorem join_addr {blocks : ∀ j : Fin rs.length, ResolvedLayout.Input (size b (rs.get j))}
    (j : Fin rs.length) (i : Fin (size b (rs.get j))) :
    (join b rs blocks).get (addr b rs j i) =
      Assembly.relocate (addr b rs j) ((blocks j).rows i) := by
  obtain ⟨_, _, read⟩ := ForMathlib.List.getElem_flatten_of_finSigmaFinEquiv
    (d := fun j : Fin rs.length => size b (rs.get j)) (chunks b rs blocks)
    List.length_ofFn (by intro k; simp [chunks]) ⟨j, i⟩
  change (chunks b rs blocks).flatten.toArray[(addr b rs j i).val]'_ = _
  erw [List.getElem_toArray]
  refine read.trans ?_
  simp only [chunks, List.getElem_ofFn]
  exact congrArg (fun f => Assembly.relocate f ((blocks j).rows i))
    (funext fun k => Fin.ext (addr_val b rs j k).symm)

/-- Physical placement at every input address. -/
@[expose] def assembly (blocks : ∀ j : Fin rs.length, ResolvedLayout.Input (size b (rs.get j))) :
    Assembly (fun j => (blocks j).rows) (join b rs blocks).get where
  addr := (place b rs).toEmbedding
  entry := join_addr b rs
  padding i outside := (outside ((place b rs).surjective i)).elim

/-- All equations submitted in one pass using the same input signatures. -/
abbrev batchRows (table : ℕ → Slot b) :=
  join b rs fun j => refresh table (rs.get j)

/-- The static address of a result in the joint graph. -/
@[expose] def jobRoot (j : Fin rs.length) :=
  Assembly.ports (addr b rs j) (resultPort (resultRow b (rs.get j)))

theorem valid_batch {rs : List Region} (ord : Plan.Each (Region.Scoped 0) 0 rs)
    (table : ℕ → Slot b) :
    ∃ v : Valid rs table (batchRows b rs table).get, ∀ j, v.result j = jobRoot b rs j := by
  have each (j : Fin rs.length) := refresh_spec table
    (ord j.val (rs.get j) (List.getElem?_eq_getElem j.isLt))
  let jobs (j : Fin rs.length) : Local table (rs.get j) :=
    ⟨refresh table (rs.get j), (each j).some⟩
  refine ⟨⟨jobs, assembly b rs (fun j => refresh table (rs.get j))⟩, fun j => ?_⟩
  unfold Valid.result Assembly.view
  change Assembly.ports (addr b rs j) (resultPort (template b (rs.get j)).root) = _
  rw [template_root b (ord j (rs.get j) (List.getElem?_eq_getElem j.isLt))]
  rfl

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
