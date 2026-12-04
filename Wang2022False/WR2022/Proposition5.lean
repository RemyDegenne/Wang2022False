/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# A weak optimality of BH

[WR22, Proposition 5]: if `𝒟(ψ)` controls the false discovery rate at level `α` for all
configurations of PRDS p-values, then `ψ⁻¹ 1 ≤ α`, and under [WR22, (29)] `𝒟(ψ)` rejects no
more than the BH procedure `𝒟(α)`.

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

/-- **A weak optimality of BH** [WR22, Proposition 5]: let `ψ` be a decreasing transform and
`α ∈ (0, 1)`. If `𝒟(ψ)` has false discovery rate at most `α` for all configurations of PRDS
p-values in `[0, 1]`, then `ψ⁻¹ 1 ≤ α`; if moreover `t ↦ t * ψ⁻¹ t` is nonincreasing on `[1, ∞)`
[WR22, (29)], then `𝒟(ψ) ⊆ 𝒟(α)` at every vector of p-values in `[0, 1]`. -/
theorem proposition_5 [Nonempty ι] {ψ : ℝ≥0∞ → ℝ≥0∞} (hψ : IsDecreasingTransform ψ)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1)
    (hFDR : ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (p : ι → Ω' → ℝ≥0∞) (N : Finset ι), (∀ k, Measurable (p k)) → (∀ k ω, p k ω ≤ 1) →
      (∀ k ∈ N, IsPVar (p k) {P'}) → IsPRDS p P' N →
      ∫⁻ ω, fdp N (eBH (fun k ↦ ψ (p k ω)) 1) ∂P' ≤ α) :
    transformInv ψ 1 ≤ α ∧
      (AntitoneOn (fun t ↦ t * transformInv ψ t) (Set.Ici 1) →
        ∀ p : ι → ℝ≥0∞, (∀ k, p k ≤ 1) → eBH (fun k ↦ ψ (p k)) 1 ⊆ eBH (fun k ↦ (p k)⁻¹) α) := by
  sorry

end Wang2022False
