/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

/-!
# Boosting likelihood ratios under arbitrary dependence

[WR22, Example 3]: for the likelihood ratio `E = exp (δ * X - δ ^ 2 / 2)` of two Gaussian
distributions with variance `1`, with `X` standard Gaussian under the null [WR22, (19)], the
conservative bound `ȳ(b) = 𝔼[α * b * E * 𝟙{α * b * E ≥ 1}]` of [WR22, (17)] is
`α * b * Φ (δ / 2 + log (α * b) / δ)`, with `Φ` the standard Gaussian distribution function. The
numerical boosting factors of the paper are not formalized.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **[WR22, Example 3]**: for a standard Gaussian `X`, `δ > 0` and `α, b > 0`, the likelihood
ratio `E = exp (δ * X - δ ^ 2 / 2)` has
`𝔼[α * b * E * 𝟙{α * b * E ≥ 1}] = α * b * Φ (δ / 2 + log (α * b) / δ)`. -/
theorem example_3 {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {δ : ℝ} (hδ : 0 < δ)
    {α b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    ∫⁻ ω, {ω | 1 ≤ ENNReal.ofReal (α * b * Real.exp (δ * X ω - δ ^ 2 / 2))}.indicator
        (fun ω ↦ ENNReal.ofReal (α * b * Real.exp (δ * X ω - δ ^ 2 / 2))) ω ∂P =
      ENNReal.ofReal (α * b * cdf (gaussianReal 0 1) (δ / 2 + Real.log (α * b) / δ)) := by
  sorry

end Wang2022False
