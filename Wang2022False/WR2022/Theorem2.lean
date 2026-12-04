/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# The FDR guarantee of the e-BH procedure

[WR22, Theorem 2]: the e-BH procedure at level `α`, applied to boosted e-values, has false
discovery rate at most `K₀ * α / K`; in particular so does the base e-BH procedure applied to
arbitrarily dependent raw e-values. The boosted e-values are `φ k (E k)` [WR22, Remark 3], with
`φ k = (b k * ·)` for the standard boosting factors `b k` [WR22, §4.2]; the boosting condition is
[WR22, (9), (11)] under arbitrary dependence and [WR22, (8), (10)] when the raw e-values are PRDS.

The PRDS case is in `Wang2022False.WR2022.Theorem2Prds`.

## Main statements

* `Wang2022False.theorem_2`: arbitrary dependence, boosting by [WR22, (11)].
* `Wang2022False.theorem_2_raw`: arbitrary dependence, raw e-values.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The FDR of e-BH with boosting under arbitrary dependence** [WR22, Theorem 2]: if the boosted
e-values `φ k (E k)` of the true nulls satisfy the boosting condition `𝔼[T (α * φ k (E k))] ≤ α`
[WR22, (9), (11)], then e-BH at level `α ∈ (0, 1)` applied to them has false discovery rate at
most `K₀ * α / K`, whatever the dependence. The transforms `φ k` need not be increasing. The
proof does not use `0 < α`, `α < 1` and that `P` is a probability measure, and it needs the
measurability of `E k` and `φ k` only for the true nulls. -/
@[nolint unusedArguments]
theorem theorem_2 [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {E : ι → Ω → ℝ≥0∞}
    (hE : ∀ k, Measurable (E k)) {φ : ι → ℝ≥0∞ → ℝ≥0∞}
    (hφ : ∀ k, Measurable (φ k)) {N : Finset ι} {α : ℝ≥0∞} (_hα0 : 0 < α) (_hα1 : α < 1)
    (hboost : ∀ k ∈ N, ∫⁻ ω, eBHTruncation (Fintype.card ι) (α * φ k (E k ω)) ∂P ≤ α) :
    ∫⁻ ω, fdp N (eBH (fun k ↦ φ k (E k ω)) α) ∂P ≤ #N * α / Fintype.card ι := by
  refine (lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation (E := fun k ω ↦ φ k (E k ω))
    (fun k _ ↦ ((hφ k).comp (hE k)).aemeasurable) α).trans ?_
  gcongr
  exact (sum_le_sum hboost).trans_eq (by simp)

/-- **The FDR of the base e-BH procedure** [WR22, Theorem 2]: applied to e-values of the true
nulls with any dependence, e-BH at level `α` has false discovery rate at most `K₀ * α / K`. This
is LMLExplore's `ProbabilityTheory.lintegral_fdp_le_of_isSelfConsistent`. It holds for every
measure `P` and every level `α ∈ [0, ∞]`. -/
theorem theorem_2_raw [Fintype ι] [DecidableEq ι] {E : ι → Ω → ℝ≥0∞}
    (hE : ∀ k, Measurable (E k)) {N : Finset ι}
    (hEN : ∀ k ∈ N, ∫⁻ ω, E k ω ∂P ≤ 1) (α : ℝ≥0∞) :
    ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P ≤ #N * α / Fintype.card ι :=
  calc ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P ≤ α * (∑ k ∈ N, ∫⁻ ω, E k ω ∂P) / Fintype.card ι :=
        lintegral_fdp_le_of_isSelfConsistent (fun k ↦ (hE k).aemeasurable)
          (fun _ ↦ isSelfConsistent_eBH) N
    _ ≤ α * #N / Fintype.card ι := by
        gcongr
        exact (Finset.sum_le_sum hEN).trans_eq (by simp)
    _ = #N * α / Fintype.card ι := by rw [mul_comm]

end Wang2022False
