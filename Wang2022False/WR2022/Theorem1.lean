/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.BenjaminiYekutieli
public import Wang2022False.WR2022.Defs

/-!
# The BH and BY procedures

[WR22, Theorem 1] recalls the false discovery rate of the BH procedure `𝒟(α)`, here e-BH applied
to the inverses of the p-values: at most `ℓ_K * K₀ * α / K` for arbitrary p-values, the bound of
the BY procedure [BY01, Theorem 1.3], with `ℓ_K = ∑_{j ≤ K} 1 / j`; at most `K₀ * α / K` for PRDS
p-values [BY01, Theorem 1.2]; and exactly `K₀ * α / K` when the null p-values are uniform and
independent of the other p-values, in `Wang2022False.WR2022.Theorem1Eq`.

## Main statements

* `Wang2022False.theorem_1`: the bound for arbitrary p-values.
* `Wang2022False.theorem_1_prds`: the bound for PRDS p-values.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
* [BY01] Y. Benjamini and D. Yekutieli, *The control of the false discovery rate in multiple
  testing under dependency*, Ann. Statist. 29 (2001).
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The false discovery rate of BH under arbitrary dependence** [WR22, Theorem 1], from
[BY01, Theorem 1.3]: if the p-values of the true nulls `N` are p-variables, with any dependence,
the BH procedure at level `α ∈ (0, 1)` has false discovery rate at most
`ℓ_K * K₀ * α / K ≤ ℓ_K * α`, with `ℓ_K = ∑_{j ≤ K} 1 / j` and `K₀ = #N`. This is
`ProbabilityTheory.lintegral_fdp_eBH_inv_le_of_isPVar`; the proof does not use the measurability
of the p-values of the false nulls, `0 < α`, `α < 1` and that `P` is a probability measure. -/
@[nolint unusedArguments]
theorem theorem_1 [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {p : ι → Ω → ℝ≥0∞}
    (_hp : ∀ k, Measurable (p k)) {N : Finset ι} (hpN : ∀ k ∈ N, IsPVar (p k) {P}) {α : ℝ≥0∞}
    (_hα0 : 0 < α) (_hα1 : α < 1) :
    ∫⁻ ω, fdp N (eBH (fun k ↦ (p k ω)⁻¹) α) ∂P ≤
        (∑ j ∈ Icc 1 (Fintype.card ι), (j : ℝ≥0∞)⁻¹) * #N * α / Fintype.card ι ∧
      (∑ j ∈ Icc 1 (Fintype.card ι), (j : ℝ≥0∞)⁻¹) * #N * α / Fintype.card ι ≤
        (∑ j ∈ Icc 1 (Fintype.card ι), (j : ℝ≥0∞)⁻¹) * α := by
  refine ⟨lintegral_fdp_eBH_inv_le_of_isPVar hpN α, ENNReal.div_le_of_le_mul ?_⟩
  calc (∑ j ∈ Icc 1 (Fintype.card ι), (j : ℝ≥0∞)⁻¹) * #N * α
      = (∑ j ∈ Icc 1 (Fintype.card ι), (j : ℝ≥0∞)⁻¹) * α * #N := by ring
    _ ≤ (∑ j ∈ Icc 1 (Fintype.card ι), (j : ℝ≥0∞)⁻¹) * α * Fintype.card ι := by
      gcongr
      exact N.card_le_univ

/-- **The false discovery rate of BH under PRDS** [WR22, Theorem 1], from [BY01, Theorem 1.2]: if
the p-values are PRDS on the true nulls `N` and those of the true nulls are p-variables, the BH
procedure at level `α` has false discovery rate at most `K₀ * α / K ≤ α`. This is LMLExplore's
`ProbabilityTheory.IsPRDS.lintegral_fdp_eBH_inv_le`. It holds for every measure `P` and every
level `α ∈ [0, ∞]`. -/
theorem theorem_1_prds [Fintype ι] [DecidableEq ι] {p : ι → Ω → ℝ≥0∞}
    (hp : ∀ k, Measurable (p k)) {N : Finset ι}
    (hpN : ∀ k ∈ N, IsPVar (p k) {P}) (hprds : IsPRDS p P N) (α : ℝ≥0∞) :
    ∫⁻ ω, fdp N (eBH (fun k ↦ (p k ω)⁻¹) α) ∂P ≤ #N * α / Fintype.card ι ∧
      (#N * α / Fintype.card ι : ℝ≥0∞) ≤ α :=
  ⟨(hprds.lintegral_fdp_eBH_inv_le hpN hp α).trans_eq (by rw [mul_comm]),
    ENNReal.div_le_of_le_mul <| by
      rw [mul_comm α]
      gcongr
      exact_mod_cast N.card_le_univ⟩

end Wang2022False
