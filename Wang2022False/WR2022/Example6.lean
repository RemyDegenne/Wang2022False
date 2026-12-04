/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Example3

/-!
# Boosting likelihood ratios under PRDS

[WR22, Example 6]: for the likelihood ratio `E = exp (δ * X - δ ^ 2 / 2)` of [WR22, Example 3],
`z(b)` and `z̄(b)` of [WR22, (22), (24)] are the maxima over `x ∈ K / 𝒦` and over `x ≥ 1` of
`x * Φ (log (α * b) / δ - log x / δ - δ / 2)`. Both formulas are the identity
`P (α * b * E ≥ x) = Φ (log (α * b) / δ - log x / δ - δ / 2)` for `x > 0`, stated here. The
numerical boosting factors of the paper are not formalized.

## Main statements

* `Wang2022False.example_6`: the tail of `α * b * E`.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **[WR22, Example 6]**: for a standard Gaussian `X`, `δ > 0`, `α, b > 0` and `x > 0`, the
likelihood ratio `E = exp (δ * X - δ ^ 2 / 2)` has
`P (α * b * E ≥ x) = Φ (log (α * b) / δ - log x / δ - δ / 2)`; so `z(b)` and `z̄(b)` are the
maxima of `x * Φ (log (α * b) / δ - log x / δ - δ / 2)` over `x ∈ K / 𝒦` and over `x ≥ 1`. The
hypothesis that `P` is a probability measure follows from `hX` and is not used. -/
@[nolint unusedArguments]
theorem example_6 [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    {δ : ℝ} (hδ : 0 < δ)
    {α b x : ℝ} (hα : 0 < α) (hb : 0 < b) (hx : 0 < x) :
    P {ω | x ≤ α * b * Real.exp (δ * X ω - δ ^ 2 / 2)} =
      ENNReal.ofReal
        (cdf (gaussianReal 0 1) (Real.log (α * b) / δ - Real.log x / δ - δ / 2)) := by
  simp_rw [le_mul_exp_iff (mul_pos hα hb) hx hδ]
  rw [hX.measure_eq (p := fun t ↦ _ ≤ t) measurableSet_Ici]
  change gaussianReal 0 1 (Set.Ici _) = _
  rw [← ofReal_measureReal, TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero,
    NNReal.coe_one, Real.sqrt_one, div_one]
  congr 2
  ring

end Wang2022False
