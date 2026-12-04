/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.EClosure

/-!
# The false discovery proportion of a set of true nulls

Additions to the API of the false discovery proportion `ProbabilityTheory.fdp` of
`LMLExplore.EValues.MultipleTesting.EClosure`.

## Main statements

* `ProbabilityTheory.fdp_eq_one`: a nonempty rejection set of true nulls has false discovery
  proportion `1`.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [DecidableEq ι] {N R : Finset ι}

/-- A nonempty rejection set made of true nulls has false discovery proportion `1`. -/
lemma fdp_eq_one (hRN : R ⊆ N) (hR : R.Nonempty) : fdp N R = 1 := by
  rw [fdp_def, inter_eq_left.2 hRN, max_eq_left (Nat.one_le_cast.2 hR.card_pos),
    ENNReal.div_self (Nat.cast_ne_zero.2 hR.card_pos.ne') (ENNReal.natCast_ne_top _)]

end ProbabilityTheory
