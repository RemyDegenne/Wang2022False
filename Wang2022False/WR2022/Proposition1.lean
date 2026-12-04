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
`ProbabilityTheory.mem_eBH_iff_le_mul_card`, with `K / (α * #(eBH e α))` in place of `t_α`; the
general form, for every level `α ∉ {0, ∞}` and with the threshold `K / (α * max k* 1)`, is
`ProbabilityTheory.mem_eBH_iff_div_le` and `ProbabilityTheory.isLeast_div_mul_max_card_eBH`, and
`Wang2022False.eBHThreshold_eq` identifies the two thresholds.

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
exactly when `e k ≥ t_α`, and `t_α * R (t_α) = K / α`, with `R t = max #{k | t ≤ e k} 1`. The
proof uses `α < 1` only through `α ≠ ∞`. -/
theorem proposition_1 (e : ι → ℝ≥0∞) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ k, k ∈ eBH e α ↔ eBHThreshold e α ≤ e k) ∧
      eBHThreshold e α * max (#{k | eBHThreshold e α ≤ e k} : ℝ≥0∞) 1 =
        Fintype.card ι / α := by
  have hα : α ≠ ∞ := (hα1.trans ENNReal.one_lt_top).ne
  rw [eBHThreshold_eq e hα0.ne' hα]
  exact ⟨fun k ↦ mem_eBH_iff_div_le hα0.ne' hα, div_mul_max_card_eBH_mul_max_card hα0.ne' hα⟩

end Wang2022False
