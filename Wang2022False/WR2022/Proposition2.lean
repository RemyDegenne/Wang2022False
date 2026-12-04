/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# Self-consistent procedures

[WR22, Proposition 2]: every self-consistent procedure has false discovery rate at most
`α * K₀ / K` for arbitrarily dependent e-values. Self-consistency is LMLExplore's
`ProbabilityTheory.IsSelfConsistent`.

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

omit [IsProbabilityMeasure P] in
/-- **The FDR of self-consistent procedures** [WR22, Proposition 2]: for e-values of the true nulls
with any dependence, every rejection set `D ω` self-consistent at level `α` for the e-values
`E · ω` has false discovery rate at most `α * K₀ / K`. The rejection set may depend on `ω` through
more than the e-values. It holds for every measure `P` and every level `α ∈ [0, ∞]`. -/
theorem proposition_2 {E : ι → Ω → ℝ≥0∞} (hE : ∀ k, Measurable (E k)) {N : Finset ι}
    (hEN : ∀ k ∈ N, ∫⁻ ω, E k ω ∂P ≤ 1) {α : ℝ≥0∞} {D : Ω → Finset ι}
    (hD : ∀ ω, IsSelfConsistent (E · ω) α (D ω)) :
    ∫⁻ ω, fdp N (D ω) ∂P ≤ α * #N / Fintype.card ι :=
  (lintegral_fdp_le_of_isSelfConsistent (fun k ↦ (hE k).aemeasurable) hD N).trans <| by
    gcongr
    exact (Finset.sum_le_sum hEN).trans_eq (by simp)

end Wang2022False
