/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs
public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.UpperPRDSFDR

/-!
# The FDR of e-BH under PRDS

[WR22, Theorem 4]: if the e-values fed to e-BH are PRDS, its false discovery rate is at most
`K₀ * z_α / K`, with `z_α = ∑_{k ∈ N} max_{x ∈ K / 𝒦} x * P (α * E' k ≥ x) / K₀` [WR22, (21)];
and `z_α ≤ α` for raw e-values. The paper asks for PRDS raw e-values and applies the theorem to
"arbitrary" nonnegative `E' k`; its proof uses the PRDS of the `E' k`, which follows from that of
the raw e-values when the `E' k` are nondecreasing transforms of them, as boosted e-values are
(erratum E3). The statement here asks for the PRDS of the `E' k`.

The general form, for every measure and every level, is
`ProbabilityTheory.IsUpperPRDS.lintegral_fdp_eBH_le`.

## Main statements

* `Wang2022False.theorem_4`: the bound.
* `Wang2022False.theorem_4_raw`: `K₀ * z_α ≤ K₀ * α` for raw e-values.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The FDR of e-BH under PRDS** [WR22, Theorem 4]: if the e-values `E k` fed to e-BH are PRDS on
the true nulls `N`, then e-BH at level `α ∈ (0, 1)` has false discovery rate at most
`(∑_{k ∈ N} max_{x ∈ K / 𝒦} x * P (α * E k ≥ x)) / K`, which is `K₀ * z_α / K` [WR22, (20)].
This is `ProbabilityTheory.IsUpperPRDS.lintegral_fdp_eBH_le`, which holds for every measure `P`
and every level `α ∈ [0, ∞]`: the proof uses neither `0 < α`, `α < 1` nor that `P` is a
probability measure. -/
@[nolint unusedArguments]
theorem theorem_4 [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {E : ι → Ω → ℝ≥0∞}
    (hE : ∀ k, Measurable (E k)) {N : Finset ι} (hprds : IsUpperPRDS E P N) {α : ℝ≥0∞}
    (_hα0 : 0 < α) (_hα1 : α < 1) :
    ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P ≤
      (∑ k ∈ N, ⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
        P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * E k ω}) / Fintype.card ι :=
  hprds.lintegral_fdp_eBH_le hE α

/-- **`z_α ≤ α` for raw e-values** [WR22, Theorem 4]: if `𝔼[E k] ≤ 1` for the true nulls, then
`∑_{k ∈ N} max_{x ∈ K / 𝒦} x * P (α * E k ≥ x) ≤ K₀ * α`. It holds for every measure `P` and
every finite level `α`. -/
theorem theorem_4_raw [Fintype ι] {E : ι → Ω → ℝ≥0∞} (hE : ∀ k, Measurable (E k))
    {N : Finset ι} (hEN : ∀ k ∈ N, ∫⁻ ω, E k ω ∂P ≤ 1) {α : ℝ≥0∞} (hα : α ≠ ∞) :
    ∑ k ∈ N, ⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
      P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * E k ω} ≤ #N * α := by
  calc ∑ k ∈ N, ⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
        P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * E k ω}
      ≤ ∑ _k ∈ N, α := Finset.sum_le_sum fun k hk ↦ iSup₂_le fun j _ ↦ by
        refine (mul_meas_ge_le_lintegral₀ ((hE k).const_mul α).aemeasurable _).trans ?_
        rw [lintegral_const_mul' _ _ hα]
        exact mul_le_of_le_one_right' (hEN k hk)
    _ = #N * α := by simp

end Wang2022False
