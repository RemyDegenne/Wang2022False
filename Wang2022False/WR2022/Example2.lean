/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs
public import LMLExplore.EValues.Calibrator

/-!
# Boosting calibrated e-values under arbitrary dependence

[WR22, Example 2]: for the calibrated e-values `E = κ * U ^ (κ - 1)` of a uniform p-value `U`
[WR22, (18)], here LMLExplore's `ProbabilityTheory.powCalibrator κ U`, the conservative bound
`ȳ(b) = 𝔼[α * b * E * 𝟙{α * b * E ≥ 1}]` of [WR22, (17)] is `(κ ^ κ * α * b) ^ (1 / (1 - κ))`; for
`κ = 1 / 2` it is `(α * b) ^ 2 / 2`, and `b = (2 / α) ^ (1 / 2)` gives `ȳ(b) = α`. The formula
needs `α * b * κ ≤ 1`, which the paper omits (erratum E2); the boosting factor
`(2 / α) ^ (1 / 2)` satisfies it.

## Main statements

* `Wang2022False.example_2`: the formula for `ȳ(b)`.
* `Wang2022False.example_2_half`: the case `κ = 1 / 2`.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **[WR22, Example 2]**: for `κ ∈ (0, 1)`, a uniform `U` on `[0, 1]` and `α * b * κ ≤ 1`, the
e-value `E = κ * U ^ (κ - 1)` has
`𝔼[α * b * E * 𝟙{α * b * E ≥ 1}] = (κ ^ κ * α * b) ^ (1 / (1 - κ))`.
The hypothesis `α * b * κ ≤ 1` is missing from the paper (erratum E2). -/
theorem example_2 {U : Ω → ℝ≥0∞} (hU : Measurable U) (hUunif : ∀ t, P {ω | U ω ≤ t} = min t 1)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {α b : ℝ≥0∞} (hαbκ : α * b * ENNReal.ofReal κ ≤ 1) :
    ∫⁻ ω, {ω | 1 ≤ α * b * powCalibrator κ (U ω)}.indicator
        (fun ω ↦ α * b * powCalibrator κ (U ω)) ω ∂P =
      (ENNReal.ofReal κ ^ κ * α * b) ^ (1 - κ)⁻¹ := by
  sorry

/-- **[WR22, Example 2], `κ = 1 / 2`**: for a uniform `U` on `[0, 1]` and `α * b ≤ 2`, the e-value
`E = U ^ (- 1 / 2) / 2` has `𝔼[α * b * E * 𝟙{α * b * E ≥ 1}] = (α * b) ^ 2 / 2`, which is `α` for
the boosting factor `b = (2 / α) ^ (1 / 2)`. -/
theorem example_2_half {U : Ω → ℝ≥0∞} (hU : Measurable U)
    (hUunif : ∀ t, P {ω | U ω ≤ t} = min t 1) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ b, α * b ≤ 2 →
      ∫⁻ ω, {ω | 1 ≤ α * b * powCalibrator (1 / 2) (U ω)}.indicator
          (fun ω ↦ α * b * powCalibrator (1 / 2) (U ω)) ω ∂P = (α * b) ^ 2 / 2) ∧
    ∫⁻ ω, {ω | 1 ≤ α * (2 / α) ^ (1 / 2 : ℝ) * powCalibrator (1 / 2) (U ω)}.indicator
        (fun ω ↦ α * (2 / α) ^ (1 / 2 : ℝ) * powCalibrator (1 / 2) (U ω)) ω ∂P = α := by
  sorry

end Wang2022False
