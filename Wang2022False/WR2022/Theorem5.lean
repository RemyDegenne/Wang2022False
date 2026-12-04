/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# The optimality of e-BH

[WR22, Theorem 5]: among the procedures `𝒢(φ)` of increasing transforms `φ`, e-BH applied to
`φ (e k)` at level `1`, those that control the false discovery rate at level `α` for all
configurations of e-values reject no more than e-BH at level `α`.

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

/-- **The optimality of e-BH** [WR22, Theorem 5]: let `φ` be an increasing transform and
`α ∈ (0, 1)`. If `𝒢(φ)` has false discovery rate at most `α` for all configurations of e-values
(every probability space, every set `N` of true nulls and all measurable e-values of the true
nulls), then `𝒢(φ) ⊆ 𝒢(α)` at every vector of e-values. -/
theorem theorem_5 {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : IsIncreasingTransform φ) {α : ℝ≥0∞} (hα0 : 0 < α)
    (hα1 : α < 1)
    (hFDR : ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (E : ι → Ω' → ℝ≥0∞) (N : Finset ι), (∀ k, Measurable (E k)) →
      (∀ k ∈ N, ∫⁻ ω, E k ω ∂P' ≤ 1) → ∫⁻ ω, fdp N (eBH (fun k ↦ φ (E k ω)) 1) ∂P' ≤ α)
    (e : ι → ℝ≥0∞) :
    eBH (fun k ↦ φ (e k)) 1 ⊆ eBH e α := by
  sorry

end Wang2022False
