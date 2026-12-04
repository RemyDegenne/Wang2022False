/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs
public import LMLExplore.EValues.Calibrator

/-!
# Boosting calibrated e-values under PRDS

[WR22, Example 5]: for the calibrated e-values `E = κ * U ^ (κ - 1)` of [WR22, Example 2],
`t * P (E ≥ t) = (κ * t ^ (- κ)) ^ (1 / (1 - κ))` for `t ≥ κ`, a nonincreasing function, so that
[WR22, (23)] holds; for `b ≥ 1`, `z(b) = max_{x ∈ K / 𝒦} x * P (α * b * E ≥ x)` [WR22, (22)] is
`P (α * b * E ≥ 1) = (κ * α * b) ^ (1 / (1 - κ))`; and by [WR22, Proposition 3] the best
boosting factor is `(κ * α ^ κ)⁻¹`. The formula for `z(b)` needs `α * b * κ ≤ 1`, which the paper
omits (erratum E2); the best boosting factor satisfies it.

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

/-- **[WR22, Example 5]**: for `κ ∈ (0, 1)`, a uniform `U` on `[0, 1]`, `E = κ * U ^ (κ - 1)` and
`α ∈ (0, 1)`:
* `t * P (E ≥ t) = (κ * t ^ (- κ)) ^ (1 / (1 - κ))` for `t ≥ κ`, and this is nonincreasing in
  `t ≥ κ`;
* for `b ≥ 1` with `α * b * κ ≤ 1` (erratum E2),
  `max_{x ∈ K / 𝒦} x * P (α * b * E ≥ x) = P (α * b * E ≥ 1) = (κ * α * b) ^ (1 / (1 - κ))`;
* `(κ * α ^ κ)⁻¹` is the largest `b` with `max_{x ∈ K / 𝒦} x * P (α * b * E ≥ x) ≤ α`. -/
theorem example_5 [Nonempty ι] {U : Ω → ℝ≥0∞} (hU : Measurable U)
    (hUunif : ∀ t, P {ω | U ω ≤ t} = min t 1) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {α : ℝ≥0∞}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ t, ENNReal.ofReal κ ≤ t →
      t * P {ω | t ≤ powCalibrator κ (U ω)} = (ENNReal.ofReal κ * t ^ (-κ)) ^ (1 - κ)⁻¹) ∧
    AntitoneOn (fun t ↦ t * P {ω | t ≤ powCalibrator κ (U ω)}) (Set.Ici (ENNReal.ofReal κ)) ∧
    (∀ b, 1 ≤ b → α * b * ENNReal.ofReal κ ≤ 1 →
      (⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
          P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * b * powCalibrator κ (U ω)}) =
        P {ω | 1 ≤ α * b * powCalibrator κ (U ω)} ∧
      P {ω | 1 ≤ α * b * powCalibrator κ (U ω)} = (ENNReal.ofReal κ * α * b) ^ (1 - κ)⁻¹) ∧
    IsGreatest {b | (⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
        P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * b * powCalibrator κ (U ω)}) ≤ α}
      (ENNReal.ofReal κ * α ^ κ)⁻¹ := by
  sorry

end Wang2022False
