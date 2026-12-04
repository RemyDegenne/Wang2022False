/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Calibrator

/-!
# The tails of the power calibrators

For `0 < κ < 1` and `t ≥ κ`, the power calibrator `x ↦ κ x ^ (κ - 1)` on `[0, 1]`
(`ProbabilityTheory.powCalibrator κ`) is at least `t` exactly at `x ≤ (κ / t) ^ (1 / (1 - κ))`.
So the calibrated e-value `κ U ^ (κ - 1)` of a uniform p-value `U` has the Pareto tail
`P (t ≤ κ U ^ (κ - 1)) = (κ / t) ^ (1 / (1 - κ))` above `κ` [WR22, Examples 2 and 5].

## Main statements

* `ProbabilityTheory.le_powCalibrator_iff`: `t ≤ κ x ^ (κ - 1)` exactly when
  `x ≤ (κ / t) ^ (1 / (1 - κ))`, for `t ≥ κ`.
* `ProbabilityTheory.measure_le_powCalibrator`: the tail of the calibrated e-value of a uniform
  p-value.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : ℝ} {t : ℝ≥0∞}

/-- For `0 < κ < 1` and `t ≥ κ`, the power calibrator `κ x ^ (κ - 1)` is at least `t` exactly
when `x ≤ (κ / t) ^ (1 / (1 - κ))`. -/
lemma le_powCalibrator_iff (hκ0 : 0 < κ) (hκ1 : κ < 1) (ht : ENNReal.ofReal κ ≤ t)
    {x : ℝ≥0∞} :
    t ≤ powCalibrator κ x ↔ x ≤ (ENNReal.ofReal κ / t) ^ (1 - κ)⁻¹ := by
  have hr : 0 < 1 - κ := sub_pos.2 hκ1
  have hκ0' : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ0).ne'
  have ht0 : t ≠ 0 := ((ENNReal.ofReal_pos.2 hκ0).trans_le ht).ne'
  rcases le_or_gt x 1 with hx | hx
  · rw [powCalibrator_of_le_one _ hx, ← neg_sub, ENNReal.rpow_neg, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inr hκ0') (Or.inr ENNReal.ofReal_ne_top), mul_comm,
      ← ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inr ENNReal.ofReal_ne_top),
      ENNReal.le_rpow_inv_iff hr]
  · -- above `1` the calibrator vanishes, and the threshold `(κ / t) ^ (1 / (1 - κ))` is at most `1`
    have hle1 : (ENNReal.ofReal κ / t) ^ (1 - κ)⁻¹ ≤ 1 :=
      ENNReal.rpow_le_one (ENNReal.div_le_of_le_mul (by simpa using ht)) (inv_nonneg.2 hr.le)
    rw [powCalibrator_of_one_lt _ hx]
    simp only [nonpos_iff_eq_zero, ht0, false_iff, not_le]
    exact hle1.trans_lt hx

/-- **The tail of a calibrated uniform p-value**: for `0 < κ < 1`, `U` with `P (U ≤ s) = min s 1`
for every `s` and `t ≥ κ`, `P (t ≤ κ U ^ (κ - 1)) = (κ / t) ^ (1 / (1 - κ))` [WR22, Example 5]. -/
lemma measure_le_powCalibrator {U : Ω → ℝ≥0∞} (hUunif : ∀ s, P {ω | U ω ≤ s} = min s 1)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (ht : ENNReal.ofReal κ ≤ t) :
    P {ω | t ≤ powCalibrator κ (U ω)} = (ENNReal.ofReal κ / t) ^ (1 - κ)⁻¹ := by
  simp_rw [le_powCalibrator_iff hκ0 hκ1 ht]
  rw [hUunif, min_eq_left (ENNReal.rpow_le_one (ENNReal.div_le_of_le_mul (by simpa using ht))
    (inv_nonneg.2 (sub_pos.2 hκ1).le))]

end ProbabilityTheory
