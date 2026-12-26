/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Iteration
meta import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Iteration

/-!
# Shared HM signatures

Check aliasing in a compacted type and disjoint placement across jobs and uses.
-/

-- No public fixtures.
set_option linter.privateModule false
-- These checks execute the table operations.
set_option linter.hashCommand false

namespace CslibFrontierTests.HindleyMilnerGraph

open Cslib.LambdaCalculus.HindleyMilner

-- Only rows 1 and 4 are live. Both children precede the root.
private def padded : Signature :=
  ⟨5, 4, fun i => if i = 4 then some (1, 1) else none⟩

private def identityShape (s : Signature) : Bool :=
  match s.edges s.root with
  | some (i, j) => s.size == 2 && i == j && (s.edges i).isNone
  | none => false

#guard identityShape padded.trim && padded.trim.root.val == 1

-- The first job is an identity. The second applies two fresh copies of its
-- signature. Each copy has one leaf and two edges to it. The two occurrences
-- refer to different roots, and the first job still refers to its own binder.
private def placed : Bool :=
  let rs : List Region := [.abs (.bvar 0), .app (.fvar 0) (.fvar 0)]
  let saved := RoundTable.savedTable 1 (fun _ : Fin 1 => padded)
  let rows := RoundTable.batchRows 1 rs (RoundTable.slotAt saved)
  match rows.toList with
  | [.abs body, .bound param, .arrow a b, .bound x, .arrow c d, .bound y,
      .app fn arg, .bound left, .bound right] =>
    body.val == 1 && param.val == 0 &&
    a == b && b == x && x.val == 3 && c == d && d == y && y.val == 5 &&
    fn.val == 7 && arg.val == 8 && left.val == 2 && right.val == 4 &&
    (List.ofFn (RoundTable.jobRoot 1 rs)).map Fin.val == [0, 12]
  | _ => false

#guard placed

end CslibFrontierTests.HindleyMilnerGraph
