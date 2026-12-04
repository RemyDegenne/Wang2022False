/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs
public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.UpperPRDSFDR

/-!
# The FDR guarantee of e-BH with boosting under PRDS

The PRDS case of [WR22, Theorem 2]: if the raw e-values are PRDS and the boosted e-values satisfy
the boosting condition [WR22, (8), (10)], e-BH applied to them has false discovery rate at most
`K₀ * α / K`. The cases of arbitrary dependence are in `Wang2022False.WR2022.Theorem2`.

## Main statements

* `Wang2022False.theorem_2_prds`: PRDS raw e-values, boosting by [WR22, (10)].

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The FDR of e-BH with boosting under PRDS** [WR22, Theorem 2]: if the raw e-values are PRDS
on the true nulls and the boosted e-values `φ k (E k)`, for nondecreasing `φ k`, satisfy the
boosting condition `max_{x ∈ K / 𝒦} x * P (α * φ k (E k) ≥ x) ≤ α` [WR22, (8), (10)], then e-BH
at level `α ∈ (0, 1)` applied to them has false discovery rate at most `K₀ * α / K`. The boosted
e-values are PRDS (`ProbabilityTheory.IsUpperPRDS.comp_monotone`), and the bound of
[WR22, Theorem 4] applies. The proof uses neither `0 < α`, `α < 1` nor that `P` is a probability
measure. -/
@[nolint unusedArguments]
theorem theorem_2_prds [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {E : ι → Ω → ℝ≥0∞} (hE : ∀ k, Measurable (E k)) {N : Finset ι} (hprds : IsUpperPRDS E P N)
    {φ : ι → ℝ≥0∞ → ℝ≥0∞} (hφ : ∀ k, Monotone (φ k)) {α : ℝ≥0∞} (_hα0 : 0 < α) (_hα1 : α < 1)
    (hboost : ∀ k ∈ N, ⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
      P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * φ k (E k ω)} ≤ α) :
    ∫⁻ ω, fdp N (eBH (fun k ↦ φ k (E k ω)) α) ∂P ≤ #N * α / Fintype.card ι := by
  refine ((hprds.comp_monotone hφ).lintegral_fdp_eBH_le
    (fun k ↦ (hφ k).measurable.comp (hE k)) α).trans ?_
  gcongr
  exact (sum_le_sum hboost).trans_eq (by simp)

end Wang2022False
