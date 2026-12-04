/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# The threshold of e-BH

[WR22, Proposition 1]: e-BH rejects exactly the hypotheses whose e-values are at least its
threshold `t_α`, and `t_α * R (t_α) = K / α`. LMLExplore has the threshold form
`ProbabilityTheory.mem_eBH_iff_le_mul_card`, with `K / (α * #(eBH e α))` in place of `t_α`.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι]

/-- **The threshold of e-BH** [WR22, Proposition 1]: for a level `α ∈ (0, 1)`, e-BH rejects `k`
exactly when `e k ≥ t_α`, and `t_α * R (t_α) = K / α`, with `R t = max #{k | t ≤ e k} 1`. -/
theorem proposition_1 (e : ι → ℝ≥0∞) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ k, k ∈ eBH e α ↔ eBHThreshold e α ≤ e k) ∧
      eBHThreshold e α * max (#{k | eBHThreshold e α ≤ e k} : ℝ≥0∞) 1 =
        Fintype.card ι / α := by
  sorry

end Wang2022False
