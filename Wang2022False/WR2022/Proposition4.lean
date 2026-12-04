/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# e-BH applied to transformed p-values

[WR22, Proposition 4]: for a decreasing transform `ψ`, the procedure `𝒟(ψ)`, e-BH at level `1`
applied to `ψ (p k)`, has false discovery rate at most `K₀ * y_ψ / K` for arbitrary p-values
[WR22, (27)] and at most `K₀ * z_ψ / K` for PRDS p-values [WR22, (28)].

## Main statements

* `Wang2022False.proposition_4`: arbitrary dependence.
* `Wang2022False.proposition_4_prds`: PRDS p-values.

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

/-- **The FDR of `𝒟(ψ)` under arbitrary dependence** [WR22, Proposition 4]: for p-values in
`[0, 1]` whose true nulls are p-variables and a decreasing transform `ψ`, the procedure `𝒟(ψ)`
has false discovery rate at most `K₀ / K * y_ψ`, with
`y_ψ = ψ⁻¹ 1 + ∑_{j=1}^{K-1} K / (j * (j + 1)) * ψ⁻¹ (K / j)` [WR22, (27)]. -/
theorem proposition_4 {p : ι → Ω → ℝ≥0∞} (hp : ∀ k, Measurable (p k)) (hp1 : ∀ k ω, p k ω ≤ 1)
    {N : Finset ι} (hpN : ∀ k ∈ N, IsPVar (p k) {P}) {ψ : ℝ≥0∞ → ℝ≥0∞}
    (hψ : IsDecreasingTransform ψ) :
    ∫⁻ ω, fdp N (eBH (fun k ↦ ψ (p k ω)) 1) ∂P ≤
      #N / Fintype.card ι * (transformInv ψ 1 + ∑ j ∈ Ico 1 (Fintype.card ι),
        (Fintype.card ι : ℝ≥0∞) / (j * (j + 1)) * transformInv ψ (Fintype.card ι / j)) := by
  sorry

/-- **The FDR of `𝒟(ψ)` under PRDS** [WR22, Proposition 4]: if moreover the p-values are PRDS on
the true nulls, `𝒟(ψ)` has false discovery rate at most `K₀ / K * z_ψ`, with
`z_ψ = max_{t ∈ K / 𝒦} t * ψ⁻¹ t` [WR22, (28)]. -/
theorem proposition_4_prds {p : ι → Ω → ℝ≥0∞} (hp : ∀ k, Measurable (p k))
    (hp1 : ∀ k ω, p k ω ≤ 1) {N : Finset ι} (hpN : ∀ k ∈ N, IsPVar (p k) {P})
    (hprds : IsPRDS p P N) {ψ : ℝ≥0∞ → ℝ≥0∞} (hψ : IsDecreasingTransform ψ) :
    ∫⁻ ω, fdp N (eBH (fun k ↦ ψ (p k ω)) 1) ∂P ≤
      #N / Fintype.card ι * ⨆ j ∈ Icc 1 (Fintype.card ι),
        (Fintype.card ι : ℝ≥0∞) / j * transformInv ψ (Fintype.card ι / j) := by
  sorry

end Wang2022False
