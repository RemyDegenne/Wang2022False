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
# Boosting likelihood ratios under PRDS

[WR22, Example 6]: for the likelihood ratio `E = exp (δ * X - δ ^ 2 / 2)` of [WR22, Example 3],
`z(b)` and `z̄(b)` of [WR22, (22), (24)] are the maxima over `x ∈ K / 𝒦` and over `x ≥ 1` of
`x * Φ (log (α * b) / δ - log x / δ - δ / 2)`. Both formulas are the identity
`P (α * b * E ≥ x) = Φ (log (α * b) / δ - log x / δ - δ / 2)` for `x > 0`, stated here. The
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

/-- **[WR22, Example 6]**: for a standard Gaussian `X`, `δ > 0`, `α, b > 0` and `x > 0`, the
likelihood ratio `E = exp (δ * X - δ ^ 2 / 2)` has
`P (α * b * E ≥ x) = Φ (log (α * b) / δ - log x / δ - δ / 2)`; so `z(b)` and `z̄(b)` are the
maxima of `x * Φ (log (α * b) / δ - log x / δ - δ / 2)` over `x ∈ K / 𝒦` and over `x ≥ 1`. -/
theorem example_6 {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {δ : ℝ} (hδ : 0 < δ)
    {α b x : ℝ} (hα : 0 < α) (hb : 0 < b) (hx : 0 < x) :
    P {ω | x ≤ α * b * Real.exp (δ * X ω - δ ^ 2 / 2)} =
      ENNReal.ofReal
        (cdf (gaussianReal 0 1) (Real.log (α * b) / δ - Real.log x / δ - δ / 2)) := by
  sorry

end Wang2022False
