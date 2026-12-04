/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# The FDR of e-BH under arbitrary dependence

[WR22, Theorem 3]: for any nonnegative random variables `E' k`, the false discovery rate of e-BH
at level `α` is `α / K * ∑_{k ∈ N} 𝔼[t_α * 𝟙{E' k ≥ t_α}]`, at most `K₀ * y_α / K` with
`y_α = ∑_{k ∈ N} 𝔼[T (α * E' k)] / K₀` [WR22, (16)]; and `y_α ≤ α` for raw e-values. The bound
is stated as `(∑_{k ∈ N} 𝔼[T (α * E' k)]) / K`, which is `K₀ * y_α / K` and needs no `K₀ ≠ 0`.

The general forms, for every level `α ∉ {0, ∞}` for the formula and every level for the bound,
are `ProbabilityTheory.lintegral_fdp_eBH_eq` and
`ProbabilityTheory.lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation`.

## Main statements

* `Wang2022False.theorem_3`: the formula and the bound.
* `Wang2022False.theorem_3_raw`: `K₀ * y_α ≤ K₀ * α` for raw e-values.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The FDR of e-BH under arbitrary dependence** [WR22, Theorem 3]: for measurable `E k` with
any dependence and a level `α ∈ (0, 1)`, the false discovery rate of e-BH for the true nulls `N`
is `α / K * ∑_{k ∈ N} 𝔼[t_α * 𝟙{E k ≥ t_α}]`, and at most `(∑_{k ∈ N} 𝔼[T (α * E k)]) / K`.
The proof uses `α < 1` only through `α ≠ ∞`, and not that `P` is a probability measure; the bound
holds for every measure and every level. -/
@[nolint unusedArguments]
theorem theorem_3 [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {E : ι → Ω → ℝ≥0∞}
    (hE : ∀ k, Measurable (E k)) (N : Finset ι) {α : ℝ≥0∞}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P =
        α / Fintype.card ι * ∑ k ∈ N, ∫⁻ ω, {ω | eBHThreshold (E · ω) α ≤ E k ω}.indicator
          (fun ω ↦ eBHThreshold (E · ω) α) ω ∂P ∧
      ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P ≤
        (∑ k ∈ N, ∫⁻ ω, eBHTruncation (Fintype.card ι) (α * E k ω) ∂P) / Fintype.card ι := by
  have hα : α ≠ ∞ := (hα1.trans ENNReal.one_lt_top).ne
  refine ⟨?_, lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation (fun k _ ↦ (hE k).aemeasurable) α⟩
  simp_rw [eBHThreshold_eq _ hα0.ne' hα, Set.indicator_apply, Set.mem_ofPred_eq]
  exact lintegral_fdp_eBH_eq hE hα0.ne' hα N

/-- **`y_α ≤ α` for raw e-values** [WR22, Theorem 3]: if `𝔼[E k] ≤ 1` for the true nulls, then
`∑_{k ∈ N} 𝔼[T (α * E k)] ≤ K₀ * α`. It holds for every measure `P` and every finite level
`α`. -/
theorem theorem_3_raw [Fintype ι] {E : ι → Ω → ℝ≥0∞} {N : Finset ι}
    (hEN : ∀ k ∈ N, ∫⁻ ω, E k ω ∂P ≤ 1)
    {α : ℝ≥0∞} (hα : α ≠ ∞) :
    ∑ k ∈ N, ∫⁻ ω, eBHTruncation (Fintype.card ι) (α * E k ω) ∂P ≤ #N * α := by
  calc ∑ k ∈ N, ∫⁻ ω, eBHTruncation (Fintype.card ι) (α * E k ω) ∂P
      ≤ ∑ k ∈ N, ∫⁻ ω, α * E k ω ∂P :=
        Finset.sum_le_sum fun k _ ↦ lintegral_mono fun ω ↦ sSup_le fun _ hy ↦ hy.2
    _ ≤ ∑ _k ∈ N, α := Finset.sum_le_sum fun k hk ↦ by
        rw [lintegral_const_mul' _ _ hα]
        exact mul_le_of_le_one_right' (hEN k hk)
    _ = #N * α := by simp

end Wang2022False
