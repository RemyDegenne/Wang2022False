/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.EBH

/-!
# The truncation of e-values to the grid of e-BH

For `K` hypotheses, the e-BH procedure at level `α` only compares the products `α * e i` with the
grid `K / 𝒦 = {K / j | 1 ≤ j ≤ K}`: it rejects `i` when `α * e i` is at least `K / k*`, for the
number `k*` of rejections. The truncation `T` [WR22, (7)] rounds a value down to this grid, or to
`0` below it: `T x` is the largest element of `K / 𝒦 ∪ {0}` that is at most `x`, that is
`T x = K / ⌈K / x⌉` for `x ≥ 1` and `T x = 0` for `x < 1`, with `T ∞ = K`.

The truncation decides how far e-values can be boosted before e-BH: if the boosted e-values
`E' k` of the true nulls satisfy `𝔼[T (α * E' k)] ≤ α`, then e-BH applied to them controls the
false discovery rate at level `α` under arbitrary dependence [WR22, (9), Theorem 3].

## Main definitions

* `ProbabilityTheory.eBHTruncation K x`: the truncation `T` of `x` to the grid of `K` hypotheses.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open scoped ENNReal

namespace ProbabilityTheory

/-- **The truncation to the grid of e-BH** [WR22, (7)]: for `K` hypotheses, the largest element
of `{K / j | 1 ≤ j ≤ K} ∪ {0}` that is at most `x`. It is `K / ⌈K / x⌉` for `1 ≤ x < ∞`, `0` for
`x < 1` and `K` for `x = ∞`. -/
noncomputable def eBHTruncation (K : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  sSup {y | y ∈ insert 0 ((fun j : ℕ ↦ (K : ℝ≥0∞) / j) '' Set.Icc 1 K) ∧ y ≤ x}

theorem eBHTruncation_def (K : ℕ) (x : ℝ≥0∞) :
    eBHTruncation K x =
      sSup {y | y ∈ insert 0 ((fun j : ℕ ↦ (K : ℝ≥0∞) / j) '' Set.Icc 1 K) ∧ y ≤ x} :=
  (rfl)

end ProbabilityTheory
