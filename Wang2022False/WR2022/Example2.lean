/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs
public import Wang2022False.ForLMLExplore.EValues.Calibrator
public import Wang2022False.ForLMLExplore.EValues.PVariable
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Boosting calibrated e-values under arbitrary dependence

[WR22, Example 2]: for the calibrated e-values `E = κ * U ^ (κ - 1)` of a uniform p-value `U`
[WR22, (18)], here LMLExplore's `ProbabilityTheory.powCalibrator κ U`, the conservative bound
`ȳ(b) = 𝔼[α * b * E * 𝟙{α * b * E ≥ 1}]` of [WR22, (17)] is `(κ ^ κ * α * b) ^ (1 / (1 - κ))`; for
`κ = 1 / 2` it is `(α * b) ^ 2 / 2`, and `b = (2 / α) ^ (1 / 2)` gives `ȳ(b) = α`. The formula
needs `α * b * κ ≤ 1`, which the paper omits (erratum E2); the boosting factor
`(2 / α) ^ (1 / 2)` satisfies it.

The law of `U` is the uniform law on `[0, 1]`
(`ProbabilityTheory.map_eq_map_ofReal_volume_restrict_Icc`), and `α * b * E ≥ 1` exactly when
`U ≤ c = (κ * α * b) ^ (1 / (1 - κ))` (`ProbabilityTheory.le_powCalibrator_iff`), so that
`ȳ(b) = ∫₀ᶜ α * b * κ * u ^ (κ - 1) du = α * b * c ^ κ`.

## Main statements

* `Wang2022False.example_2`: the formula for `ȳ(b)`.
* `Wang2022False.example_2_half`: the case `κ = 1 / 2`.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory Set
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **[WR22, Example 2]**: for `κ ∈ (0, 1)`, a uniform `U` on `[0, 1]` and `α * b * κ ≤ 1`, the
e-value `E = κ * U ^ (κ - 1)` has
`𝔼[α * b * E * 𝟙{α * b * E ≥ 1}] = (κ ^ κ * α * b) ^ (1 / (1 - κ))`.
The hypothesis `α * b * κ ≤ 1` is missing from the paper (erratum E2). The proof does not use that
`P` is a probability measure, which follows from the law of `U`. -/
@[nolint unusedArguments]
theorem example_2 [IsProbabilityMeasure P] {U : Ω → ℝ≥0∞} (hU : Measurable U)
    (hUunif : ∀ t, P {ω | U ω ≤ t} = min t 1) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {α b : ℝ≥0∞} (hαbκ : α * b * ENNReal.ofReal κ ≤ 1) :
    ∫⁻ ω, {ω | 1 ≤ α * b * powCalibrator κ (U ω)}.indicator
        (fun ω ↦ α * b * powCalibrator κ (U ω)) ω ∂P =
      (ENNReal.ofReal κ ^ κ * α * b) ^ (1 - κ)⁻¹ := by
  rw [mul_assoc (ENNReal.ofReal κ ^ κ)]
  set a := α * b with ha_def
  clear_value a
  have hr : 0 < 1 - κ := sub_pos.2 hκ1
  have hr' : 0 ≤ (1 - κ)⁻¹ := inv_nonneg.2 hr.le
  have hk0 : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ0).ne'
  have hpow : Measurable (powCalibrator κ) :=
    (isPToECalibrator_powCalibrator hκ0 hκ1.le).measurable
  set g : ℝ≥0∞ → ℝ≥0∞ :=
    {u | 1 ≤ a * powCalibrator κ u}.indicator (fun u ↦ a * powCalibrator κ u) with hg_def
  have hg : Measurable g := (measurable_const.mul hpow).indicator
    (measurableSet_le measurable_const (measurable_const.mul hpow))
  -- the integral against the uniform law on `[0, 1]`
  change ∫⁻ ω, g (U ω) ∂P = _
  rw [← lintegral_map hg hU, map_eq_map_ofReal_volume_restrict_Icc hU hUunif,
    lintegral_map hg ENNReal.measurable_ofReal]
  rcases eq_or_ne a 0 with ha0 | ha0
  · have (u : ℝ≥0∞) : g u = 0 := by simp [g, ha0]
    simp [this, ha0, ENNReal.zero_rpow_of_pos (inv_pos.2 hr)]
  have hatop : a ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.top_mul hk0] at hαbκ
    exact absurd hαbκ (by simp)
  have hka : ENNReal.ofReal κ ≤ a⁻¹ := ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm])
  -- `c = (κ a) ^ (1 / (1 - κ))`: `1 ≤ a * κ * x ^ (κ - 1)` exactly when `x ≤ c`
  set c := (ENNReal.ofReal κ / a⁻¹) ^ (1 - κ)⁻¹ with hc_def
  have hc1 : c ≤ 1 := ENNReal.rpow_le_one (ENNReal.div_le_of_le_mul (by simpa using hka)) hr'
  have hctop : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  have hc1' : c.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hc1)
  have h_eq : ∀ x ∈ Ioc (0 : ℝ) 1, g (ENNReal.ofReal x) = (Iic c.toReal).indicator
      (fun x ↦ a * ENNReal.ofReal κ * ENNReal.ofReal (x ^ (κ - 1))) x := by
    intro x hx
    have hx1 : ENNReal.ofReal x ≤ 1 := ENNReal.ofReal_le_one.2 hx.2
    have h_iff : 1 ≤ a * powCalibrator κ (ENNReal.ofReal x) ↔ x ≤ c.toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hctop, ← le_powCalibrator_iff hκ0 hκ1 hka, mul_comm,
        ← ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hatop), one_div]
    have hval : a * powCalibrator κ (ENNReal.ofReal x) =
        a * ENNReal.ofReal κ * ENNReal.ofReal (x ^ (κ - 1)) := by
      rw [powCalibrator_of_le_one _ hx1, ENNReal.ofReal_rpow_of_pos hx.1, mul_assoc]
    rw [hval] at h_iff
    simp only [hg_def, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic, hval, h_iff]
  rw [← setLIntegral_congr Ioc_ae_eq_Icc, setLIntegral_congr_fun measurableSet_Ioc h_eq,
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm, Set.Ioc_inter_Iic, min_eq_right hc1', ← setLIntegral_congr Ioo_ae_eq_Ioc,
    lintegral_const_mul _ (by fun_prop),
    TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) ENNReal.toReal_nonneg, sub_add_cancel,
    ENNReal.ofReal_div_of_pos hκ0, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hκ0.le,
    ENNReal.ofReal_toReal hctop, mul_assoc, ENNReal.mul_div_cancel hk0 ENNReal.ofReal_ne_top,
    hc_def, div_eq_mul_inv, inv_inv, ← ENNReal.rpow_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg hr' hκ0.le),
    ENNReal.mul_rpow_of_nonneg _ _ hr', ← ENNReal.rpow_mul]
  calc a * ((ENNReal.ofReal κ) ^ ((1 - κ)⁻¹ * κ) * a ^ ((1 - κ)⁻¹ * κ))
      = (ENNReal.ofReal κ) ^ (κ * (1 - κ)⁻¹) * (a ^ (1 : ℝ) * a ^ ((1 - κ)⁻¹ * κ)) := by
        rw [ENNReal.rpow_one, mul_comm κ]
        ring
    _ = (ENNReal.ofReal κ) ^ (κ * (1 - κ)⁻¹) * a ^ (1 - κ)⁻¹ := by
        rw [← ENNReal.rpow_add _ _ ha0 hatop]
        congr 2
        field_simp
        ring

/-- **[WR22, Example 2], `κ = 1 / 2`**: for a uniform `U` on `[0, 1]` and `α * b ≤ 2`, the e-value
`E = U ^ (- 1 / 2) / 2` has `𝔼[α * b * E * 𝟙{α * b * E ≥ 1}] = (α * b) ^ 2 / 2`, which is `α` for
the boosting factor `b = (2 / α) ^ (1 / 2)`. -/
theorem example_2_half [IsProbabilityMeasure P] {U : Ω → ℝ≥0∞} (hU : Measurable U)
    (hUunif : ∀ t, P {ω | U ω ≤ t} = min t 1) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ b, α * b ≤ 2 →
      ∫⁻ ω, {ω | 1 ≤ α * b * powCalibrator (1 / 2) (U ω)}.indicator
          (fun ω ↦ α * b * powCalibrator (1 / 2) (U ω)) ω ∂P = (α * b) ^ 2 / 2) ∧
    ∫⁻ ω, {ω | 1 ≤ α * (2 / α) ^ (1 / 2 : ℝ) * powCalibrator (1 / 2) (U ω)}.indicator
        (fun ω ↦ α * (2 / α) ^ (1 / 2 : ℝ) * powCalibrator (1 / 2) (U ω)) ω ∂P = α := by
  have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h (b : ℝ≥0∞) (hb : α * b ≤ 2) :
      ∫⁻ ω, {ω | 1 ≤ α * b * powCalibrator (1 / 2) (U ω)}.indicator
        (fun ω ↦ α * b * powCalibrator (1 / 2) (U ω)) ω ∂P = (α * b) ^ 2 / 2 := by
    have hb' : α * b * ENNReal.ofReal (1 / 2) ≤ 1 := by
      rw [hhalf, ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by simpa using hb)
    rw [example_2 hU hUunif (by norm_num) (by norm_num) hb', hhalf,
      show ((1 : ℝ) - 1 / 2)⁻¹ = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, mul_assoc, mul_pow,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [div_eq_mul_inv, mul_comm]
  refine ⟨h, ?_⟩
  have hαtop : α ≠ ∞ := hα1.ne_top
  have hsq : (α * (2 / α) ^ (1 / 2 : ℝ)) ^ 2 = 2 * α := by
    rw [mul_pow, ← ENNReal.rpow_natCast ((2 / α) ^ _), ← ENNReal.rpow_mul]
    norm_num
    rw [div_eq_mul_inv, pow_two, show α * α * (2 * α⁻¹) = α * α⁻¹ * 2 * α by ring,
      ENNReal.mul_inv_cancel hα0.ne' hαtop, one_mul]
  have hb : α * (2 / α) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← ENNReal.rpow_le_rpow_iff two_pos, ENNReal.rpow_two, ENNReal.rpow_two, hsq]
    calc 2 * α ≤ 2 * 1 := mul_le_mul_right hα1.le 2
      _ ≤ 2 ^ 2 := by norm_num
  rw [h _ hb, hsq, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

end Wang2022False
