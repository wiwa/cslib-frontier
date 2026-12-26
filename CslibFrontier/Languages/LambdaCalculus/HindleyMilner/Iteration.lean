/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Placement
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Mandatory
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Trim
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Execution

/-!
# Fixed-point iteration for let-polymorphic inference

The initial snapshot admits every instance. On each successful pass the
batch solver specializes all declarations using the same old snapshot.
No topological sort or choice of a ready queue enters the update.

## Main results

* `Plan.rowCount_eq` counts the syntax and one block per invocation.
* `RoundTable.Snapshot.invariant` shows that each saved pass settles
  another level while preserving every final instance.
* `RoundTable.Snapshot.accepts` rules out early rejection of a typable term.
* `RoundTable.Snapshot.output_iff` recovers exactly the source typings at
  the root port when its inputs are ready.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph

universe u v

namespace Plan

open RoundTable

variable (p : Plan) (n b : ℕ)

/-- The distinguished job follows all let definitions. -/
@[expose] def lastIndex : Fin (p.jobs n).length :=
  ⟨p.defs.length, by simp [jobs]⟩

/-- Total input rows, including one slot per reference. -/
abbrev rowCount := volume b (p.jobs n)

/-- Number of dependency levels on a longest path ending at the answer. -/
@[expose] def levels := Schedule.time (p.jobs n) p.defs.length

theorem rowCount_eq :
    p.rowCount n b = p.references * (b + 1) + (p.nodes + n) := by
  rw [rowCount, volume_eq, job_references, job_nodes]

theorem rowCount_le {p : Plan} {e : Expr} {n : ℕ} (eq : plan n e = some p) (b : ℕ) :
    p.rowCount n b ≤ (3 * (n + e.lambdaDepth) + b + 7) * e.nodes := by
  rw [rowCount, volume_eq]
  have le := Nat.add_le_add (Nat.mul_le_mul_right (b + 1) (plan_references eq)) (plan_size eq).2
  rw [Nat.mul_comm e.nodes (b + 1), ← Nat.add_mul] at le
  rwa [show 3 * (n + e.lambdaDepth) + b + 7 =
    b + 1 + (3 * (n + e.lambdaDepth) + 6) by omega]

theorem levels_le_lets {p : Plan} {e : Expr} {n : ℕ} (eq : plan n e = some p) :
    p.levels n ≤ e.lets + 1 := by
  rw [← (plan_size eq).1]
  exact Schedule.bounded

end Plan

namespace RoundTable

variable {Base : Type u} {X : Type v} {db : Results Base} {b k i n : ℕ}
  {rs : List Region} {r : Region} {table : ℕ → Slot b}

/-- A signature needs space in the next table if some job reads it. -/
@[expose] def Demanded (rs : List Region) (i : ℕ) : Prop :=
  ∃ j : Fin rs.length, i ∈ (rs.get j).reads

theorem Demanded.of_read (get : rs[i]? = some r) {j} (read : j ∈ r.reads) : Demanded rs j := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
  exact ⟨⟨i, hi⟩, read⟩

theorem Demanded.lt_defs {p : Plan} (ord : p.Ordered n 0)
    (used : Demanded (p.jobs n) i) : i < p.defs.length := by
  obtain ⟨j, read⟩ := used
  have scopeOK : Region.Scoped 0 j.val ((p.jobs n).get j) := by
    simpa using Plan.ordered_jobs ord j.val _ (List.getElem?_eq_getElem j.isLt)
  have bound : j.val ≤ p.defs.length := by simpa [Plan.jobs] using j.isLt
  exact (scopeOK.read_lt i read).trans_le bound

/-- All final types are still admitted, and no others are admitted at
declarations whose dependencies have already been resolved. -/
structure Invariant (rs : List Region) (db : Results Base) (X : Type v)
    (k : ℕ) (table : ℕ → Slot b) : Prop where
  /-- Later specialization never needs a type discarded so far. -/
  keeps : ∀ {i r}, rs[i]? = some r → Demanded rs i → ∀ a : Mono Base X,
    Region.Instance (db i) a → (table i).signature.Admits a
  /-- The first `k` levels are exact. -/
  stable : ∀ {i r}, rs[i]? = some r → Demanded rs i → Schedule.time rs i ≤ k →
    ∀ a : Mono Base X,
    (table i).signature.Admits a → Region.Instance (db i) a

/-- Only results used in the next pass need to fit. In an ordered plan
the final job has no readers. -/
@[expose] def Fits (rs : List Region) (b : ℕ) (answers : Fin rs.length → Signature) : Prop :=
  ∀ j : Fin rs.length, Demanded rs j → (answers j).trim.size ≤ b + 1

/-- Compact each answer once. Every consumer of a given definition reads
the same stored slot, with fresh addresses supplied by its own block. -/
def savedTable (b : ℕ) {m : ℕ} (answers : Fin m → Signature) : Vector (Slot b) m :=
  -- A slot wraps just a function. Build the signatures first so compaction
  -- cannot be delayed until each descriptor lookup.
  let compact := Vector.ofFn fun j => (answers j).trim
  compact.map fun s => if fits : s.size ≤ b + 1 then Slot.save s fits else Slot.blank b

/-- Interpret a finite table on declaration numbers. With ordered jobs and
`Fits`, neither a missing entry nor a capacity fallback can be read. -/
def slotAt {m : ℕ} (slots : Vector (Slot b) m) (i : ℕ) : Slot b :=
  if h : i < m then slots[i] else Slot.blank b

variable {answers : Fin rs.length → Signature}

theorem savedTable_get (fits : Fits rs b answers) (j : Fin rs.length)
    (use : Demanded rs j) :
    slotAt (savedTable b answers) j = Slot.save (answers j).trim (fits j use) := by
  simp [slotAt, savedTable, j.isLt, fits j use]

/-- Tables reached from blank slots by successful solves and copies.
Each solve may use its own row placement and memory layout. -/
inductive Snapshot (rs : List Region) (Base : Type u) {b : ℕ} : ℕ → (ℕ → Slot b) → Prop
  /-- No job has run yet. -/
  | initial : Snapshot rs Base 0 (fun _ => Slot.blank b)
  /-- Each copy reads the result of the same solve. -/
  | update {t n M w waves : ℕ} {table : ℕ → Slot b} {rows : Fin n → ScopedRow n}
      {layout : InferenceLayout n M} {mem : Memory M w} {answers : Fin rs.length → Signature}
      (prev : Snapshot rs Base t table) (v : Valid rs table rows)
      (res : InferenceResult layout Base rows mem waves)
      (read : ∀ j, output layout mem (v.result j) = some (answers j))
      (fits : Fits rs b answers) : Snapshot rs Base (t + 1) (slotAt (savedTable b answers))

variable {M w waves : ℕ} {rows : Fin n → ScopedRow n} {layout : InferenceLayout n M}
  {mem : Memory M w}

theorem Valid.saved_iff (v : Valid rs table rows)
    (res : InferenceResult layout Base rows mem waves)
    (read : ∀ j, output layout mem (v.result j) = some (answers j))
    (fits : Fits rs b answers) (j : Fin rs.length) (use : Demanded rs j) (a : Mono Base X) :
    (slotAt (savedTable b answers) j).signature.Admits a ↔ Possible table (rs.get j) a := by
  obtain ⟨_, gen⟩ := output_generic res (read j)
  have accept := (output_isSome_iff _).mp (Option.isSome_of_eq_some (read j))
  rw [savedTable_get fits j use, Slot.save_iff, Signature.trim_admits_iff gen,
    ← v.at_job res accept, read]
  simp

namespace Invariant

variable (ord : Plan.Each (Region.Scoped 0) 0 rs)
  (solved : ∀ {i r}, rs[i]? = some r → Demanded rs i → Region.Solved db X i r)
  (inv : Invariant rs db X k table)

theorem initial (db : Results Base) (X : Type v) (b : ℕ) :
    Invariant rs db X 0 (fun _ => Slot.blank b) where
  keeps _ _ a _ := Slot.blank_admits b a
  stable get _ early := absurd early (Nat.not_le.mpr (Schedule.positive get))

private theorem scope_at (h : Plan.Each (Region.Scoped 0) 0 rs)
    (get : rs[i]? = some r) : r.Scoped 0 i := by
  simpa using h i r get

include inv ord in
theorem allows (get : rs[i]? = some r) {a : Mono Base X}
    (ty : Region.Types db [] r a) : Possible table r a := by
  have scopeOK := scope_at ord get
  obtain ⟨ts, inst, sol⟩ := (Region.types_iff (Δ := []) scopeOK).mp ty
  refine ⟨ts, inputs_of_instances (fun j read => ?_) inst, sol⟩
  have hi := List.getElem?_eq_some_iff.mp get
  have hj : j < rs.length := lt_trans (scopeOK.read_lt j read) hi.choose
  exact inv.keeps (List.getElem?_eq_getElem hj) (Demanded.of_read get read)

include inv ord in
theorem exact_inputs (get : rs[i]? = some r) (ready : Schedule.time rs i ≤ k + 1)
    (j : ℕ) (read : j ∈ r.reads) (t : Mono Base X) :
    (table j).signature.Admits t ↔ Region.Instance (db j) t := by
  have scopeOK := scope_at ord get
  have hj : j < rs.length :=
    lt_trans (scopeOK.read_lt j read) (List.getElem?_eq_some_iff.mp get).choose
  have found := List.getElem?_eq_getElem hj
  have earlier := (Schedule.ready get).mp ready j read (scopeOK.read_lt j read)
  have used := Demanded.of_read get read
  exact ⟨inv.stable found used earlier t, inv.keeps found used t⟩

include inv ord in
theorem exact_at (get : rs[i]? = some r) (ready : Schedule.time rs i ≤ k + 1)
    (a : Mono Base X) : Possible table r a ↔ Region.Types db [] r a :=
  possible_iff (scope_at ord get) (inv.exact_inputs ord get ready)

include inv ord solved in
theorem step {v : Valid rs table rows} (res : InferenceResult layout Base rows mem waves)
    (read : ∀ j, output layout mem (v.result j) = some (answers j))
    (fits : Fits rs b answers) : Invariant rs db X (k + 1) (slotAt (savedTable b answers)) := by
  have update := v.saved_iff (X := X) res read fits
  constructor
  · intro i r get used a inst
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
    have goalAt := solved get used
    exact (update ⟨i, hi⟩ used a).mpr (inv.allows ord get ((goalAt a).mp inst))
  · intro i r get used ready a inst
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
    have goalAt := solved get used
    exact (goalAt a).mpr ((inv.exact_at ord get ready a).mp ((update ⟨i, hi⟩ used a).mp inst))

variable {p : Plan} {e : Expr} {Δ : List (Mono Base X)} {a : Mono Base X}
    (eq : plan Δ.length e = some p)
    (ok : Plan.Each (Region.Solved db X) 0 (p.jobs Δ.length))
    (current : Invariant (p.jobs Δ.length) db X k table)

include eq ok current in
theorem all_possible (typed : Typing (Δ.map Scheme.mono) e a)
    (j : Fin (p.jobs Δ.length).length) :
    ∃ t : Mono Base X, Possible table ((p.jobs Δ.length).get j) t := by
  have get := List.getElem?_eq_getElem j.isLt
  obtain ⟨t, ty⟩ := Plan.all_typed eq typed ok get
  exact ⟨t, current.allows (Plan.ordered_jobs (plan_ordered eq)) get ty⟩

include eq ok current in
theorem last_iff (done : Schedule.time (p.jobs Δ.length) p.defs.length ≤ k + 1) :
    Possible table (Region.abstract Δ.length p.root) (Region.curry Δ a) ↔
      Typing (Δ.map Scheme.mono) e a := by
  have get := p.last_job Δ.length
  have root := ok _ _ get
  rw [Nat.zero_add] at root
  exact (current.exact_at (Plan.ordered_jobs (plan_ordered eq)) get done _).trans
    ((root _).symm.trans (Plan.last_iff eq ok))

end Invariant

namespace Snapshot

theorem invariant (snap : Snapshot rs Base k table) (ord : Plan.Each (Region.Scoped 0) 0 rs)
    (solved : ∀ {i r}, rs[i]? = some r → Demanded rs i → Region.Solved db X i r) :
    Invariant rs db X k table := by
  induction snap with
  | initial => exact Invariant.initial _ _ _
  | update _ _ res read fits ih => exact ih.step ord solved res read fits

variable {p : Plan} {e : Expr} {Δ : List (Mono Base X)} {a : Mono Base X}
  (eq : plan Δ.length e = some p) (snap : Snapshot (p.jobs Δ.length) Base k table)

theorem on_plan {n : ℕ} (snap : Snapshot (p.jobs n) Base k table) (ord : p.Ordered n 0)
    (solved : Plan.Each (Region.Solved db X) 0 (p.jobs n)) :
    Invariant (p.jobs n) db X k table := by
  apply snap.invariant (Plan.ordered_jobs ord)
  intro i r get _
  simpa using solved i r get

include eq snap in
theorem accepts (v : Valid (p.jobs Δ.length) table rows)
    (res : InferenceResult layout Base rows mem waves)
    (typed : Typing (Δ.map Scheme.mono) e a) : layout.Accepts mem := by
  have ord := plan_ordered eq
  obtain ⟨_, ok⟩ := Plan.exists_solved (Plan.ordered_jobs ord) Base X
  exact v.accepts res ((snap.on_plan ord ok).all_possible eq ok typed)

include eq snap in
/-- Once the root is ready, reading its port in the joint table gives
exactly the valid combinations of outer assumptions and result type. -/
theorem output_iff {layout : InferenceLayout (p.rowCount Δ.length b) M}
    (ready : p.levels Δ.length ≤ k + 1)
    (res : InferenceResult layout Base (batchRows b (p.jobs Δ.length) table).get mem waves) :
    (∃ s, output layout mem (jobRoot b (p.jobs Δ.length) (p.lastIndex Δ.length)) = some s ∧
      s.Admits (Region.curry Δ a)) ↔ Typing (Δ.map Scheme.mono) e a := by
  have ord := plan_ordered eq
  have jobs := Plan.ordered_jobs ord
  obtain ⟨v, ports⟩ := valid_batch b jobs table
  by_cases acc : layout.Accepts mem
  · obtain ⟨_, ok⟩ := Plan.exists_solved jobs Base X
    have get : (p.jobs Δ.length).get (p.lastIndex Δ.length) =
        Region.abstract Δ.length p.root := by
      exact Option.some.inj ((List.getElem?_eq_getElem (p.lastIndex Δ.length).isLt).symm.trans
        (p.last_job Δ.length))
    rw [← ports, v.at_job res acc, get]
    exact (snap.on_plan ord ok).last_iff eq ok ready
  · simp only [output, ite_eq_right acc, reduceCtorEq, false_and, exists_false, false_iff]
    exact fun ty => acc (snap.accepts eq v res ty)

end Snapshot

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
