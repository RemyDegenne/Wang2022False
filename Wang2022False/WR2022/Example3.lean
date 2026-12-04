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
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Tilted

/-!
# Boosting likelihood ratios under arbitrary dependence

[WR22, Example 3]: for the likelihood ratio `E = exp (δ * X - δ ^ 2 / 2)` of two Gaussian
distributions with variance `1`, with `X` standard Gaussian under the null [WR22, (19)], the
conservative bound `ȳ(b) = 𝔼[α * b * E * 𝟙{α * b * E ≥ 1}]` of [WR22, (17)] is
`α * b * Φ (δ / 2 + log (α * b) / δ)`, with `Φ` the standard Gaussian distribution function. The
numerical boosting factors of the paper are not formalized.

Under the change of measure of density `E`, `X` is Gaussian with mean `δ`
(`TauCeti.Probability.gaussianReal_tilted_mul`), and `α * b * E ≥ 1` exactly when
`X ≥ δ / 2 - log (α * b) / δ`; the upper tail of `𝒩(δ, 1)` is
`TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf`.

## Main statements

* `Wang2022False.le_mul_exp_iff`: `x ≤ a * exp (δ * t - δ ^ 2 / 2)` exactly when
  `t ≥ (log x - log a) / δ + δ / 2`.
* `Wang2022False.example_3`: the formula for `ȳ(b)`.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- `x ≤ a * exp (δ * t - δ ^ 2 / 2)` exactly when `t ≥ (log x - log a) / δ + δ / 2`, for
`a, x, δ > 0`: the event `{α * b * E ≥ x}` for the likelihood ratio `E` of [WR22, Example 3],
read on the Gaussian observation. -/
lemma le_mul_exp_iff {a x δ t : ℝ} (ha : 0 < a) (hx : 0 < x) (hδ : 0 < δ) :
    x ≤ a * Real.exp (δ * t - δ ^ 2 / 2) ↔ (Real.log x - Real.log a) / δ + δ / 2 ≤ t := by
  rw [← Real.log_le_log_iff hx (by positivity), Real.log_mul ha.ne' (Real.exp_pos _).ne',
    Real.log_exp, div_add' _ _ _ hδ.ne', div_le_iff₀ hδ]
  constructor <;> intro h <;> nlinarith

/-- **[WR22, Example 3]**: for a standard Gaussian `X`, `δ > 0` and `α, b > 0`, the likelihood
ratio `E = exp (δ * X - δ ^ 2 / 2)` has
`𝔼[α * b * E * 𝟙{α * b * E ≥ 1}] = α * b * Φ (δ / 2 + log (α * b) / δ)`. The hypothesis that `P`
is a probability measure follows from `hX` and is not used. -/
@[nolint unusedArguments]
theorem example_3 [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    {δ : ℝ} (hδ : 0 < δ) {α b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    ∫⁻ ω, {ω | 1 ≤ ENNReal.ofReal (α * b * Real.exp (δ * X ω - δ ^ 2 / 2))}.indicator
        (fun ω ↦ ENNReal.ofReal (α * b * Real.exp (δ * X ω - δ ^ 2 / 2))) ω ∂P =
      ENNReal.ofReal (α * b * cdf (gaussianReal 0 1) (δ / 2 + Real.log (α * b) / δ)) := by
  have hab : 0 < α * b := mul_pos hα hb
  -- the integrand is a function of `X`, an indicator of `[δ / 2 - log (α * b) / δ, ∞)`
  have h (ω : Ω) : {ω | 1 ≤ ENNReal.ofReal (α * b * Real.exp (δ * X ω - δ ^ 2 / 2))}.indicator
      (fun ω ↦ ENNReal.ofReal (α * b * Real.exp (δ * X ω - δ ^ 2 / 2))) ω =
      (Ici ((Real.log 1 - Real.log (α * b)) / δ + δ / 2)).indicator (fun t ↦
        ENNReal.ofReal (α * b) * ENNReal.ofReal (Real.exp (δ * t - δ ^ 2 / 2))) (X ω) := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ici, ENNReal.one_le_ofReal,
      le_mul_exp_iff hab one_pos hδ, ← ENNReal.ofReal_mul hab.le]
  simp_rw [h]
  -- the change of measure of density `E` turns `𝒩(0, 1)` into `𝒩(δ, 1)`
  have htilt (y : ℝ) : ∫⁻ t in Ici y, ENNReal.ofReal (Real.exp (δ * t - δ ^ 2 / 2))
      ∂gaussianReal 0 1 = gaussianReal δ 1 (Ici y) := by
    have h := TauCeti.Probability.gaussianReal_tilted_mul 0 1 δ
    rw [zero_add, NNReal.coe_one, one_mul] at h
    rw [← h, tilted_apply' _ _ measurableSet_Ici]
    have hZ : ∫ x, Real.exp (δ * x) ∂gaussianReal 0 1 = Real.exp (δ ^ 2 / 2) := by
      simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) δ
    simp_rw [hZ, ← Real.exp_sub]
  rw [hX.lintegral_comp ((Measurable.indicator (by fun_prop) measurableSet_Ici).aemeasurable),
    lintegral_indicator measurableSet_Ici, lintegral_const_mul _ (by fun_prop), htilt,
    ← ofReal_measureReal, TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf δ one_ne_zero,
    NNReal.coe_one, Real.sqrt_one, div_one, ← ENNReal.ofReal_mul hab.le]
  congr 3
  simp only [Real.log_one]
  ring

end Wang2022False
