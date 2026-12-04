/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# Sharpness of the FDR bound of e-BH

[WR22, Example 4]: the bound `K₀ * α / K` of [WR22, Theorems 2 and 3] on the false discovery
rate of e-BH under arbitrary dependence is attained: by e-values of the true nulls all equal to
`K / (K₀ * α)` on an event of probability `α * K₀ / K` and `0` elsewhere, and e-values `0` for
the other hypotheses.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι]

/-- **The FDR bound of e-BH is sharp** [WR22, Example 4]: let `N` be a nonempty set of true nulls,
`α ∈ (0, 1)` and `A` an event of probability `α * K₀ / K`. The e-values `E k = K / (K₀ * α) * 𝟙_A`
for `k ∈ N` and `E k = 0` otherwise are e-values for the true nulls, and e-BH at level `α`
applied to them has false discovery rate exactly `α * K₀ / K`. -/
theorem example_4 {N : Finset ι} (hN : N.Nonempty) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1)
    {A : Set Ω} (hA : MeasurableSet A) (hPA : P A = α * #N / Fintype.card ι)
    {E : ι → Ω → ℝ≥0∞} (hEN : ∀ k ∈ N, E k = A.indicator fun _ ↦ Fintype.card ι / (#N * α))
    (hE : ∀ k ∉ N, E k = 0) :
    (∀ k ∈ N, ∫⁻ ω, E k ω ∂P = 1) ∧
      ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P = α * #N / Fintype.card ι := by
  sorry

end Wang2022False
