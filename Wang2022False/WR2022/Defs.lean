/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.Threshold
public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.Truncation
public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.UpperPRDS

/-!
# The objects of the paper

Hypotheses are indexed by a finite type `ι`, with `K = Fintype.card ι`. The base e-BH procedure
`𝒢(α)` of [WR22] is LMLExplore's `ProbabilityTheory.eBH`, its false discovery proportion
`F / max R 1` for the true nulls `N` is `ProbabilityTheory.fdp N`, and the false discovery rate is
the expectation of the latter. The BH procedure `𝒟(α)` is e-BH applied to the inverses of the
p-values: `eBH (fun k ↦ (p k)⁻¹) α` [WR22, §4.1].

This file defines what the paper adds:

* `Wang2022False.eBHThreshold e α`: the threshold `t_α` of e-BH [WR22, (6)], which is
  `K / (α * max k* 1)` for the number `k*` of rejections of e-BH (`Wang2022False.eBHThreshold_eq`);
* `Wang2022False.IsIncreasingTransform φ`: the increasing transforms of [WR22, §6.4], with which
  the procedure `𝒢(φ)` is e-BH at level `1` applied to `φ (e k)`;
* `Wang2022False.IsDecreasingTransform ψ` and `Wang2022False.transformInv ψ`: the decreasing
  transforms of [WR22, §6.5] and their inverses `ψ⁻¹`, with which the procedure `𝒟(ψ)` is e-BH at
  level `1` applied to `ψ (p k)`.

The truncation `T` [WR22, (7)] and the PRDS condition for e-values [WR22, §3] are library-shaped:
`ProbabilityTheory.eBHTruncation` and `ProbabilityTheory.IsUpperPRDS`, in `ForLMLExplore/`.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace Wang2022False

variable {ι : Type*} [Fintype ι]

/-- **The threshold of e-BH** [WR22, (6)]: `t_α = inf {t | t * R t ≥ K / α}`, with
`R t = max #{k | t ≤ e k} 1` the number of e-values at least `t`, or `1` if there is none. e-BH
rejects exactly the hypotheses whose e-values are at least `t_α` [WR22, Proposition 1]. The paper
takes the infimum over `t ∈ [0, ∞)`; for `α ≠ 0` it is attained at `t < ∞`, so taking it over
`[0, ∞]` gives the same value. -/
noncomputable def eBHThreshold (e : ι → ℝ≥0∞) (α : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {t | (Fintype.card ι : ℝ≥0∞) / α ≤ t * max (#{k | t ≤ e k} : ℝ≥0∞) 1}

/-- **The threshold of e-BH through its number of rejections** [WR22, proof of Proposition 1]:
for a level `α ∉ {0, ∞}`, `t_α = K / (α * max k* 1)`, with `k*` the number of rejections of
e-BH. -/
lemma eBHThreshold_eq (e : ι → ℝ≥0∞) {α : ℝ≥0∞} (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    eBHThreshold e α = Fintype.card ι / (α * max (#(ProbabilityTheory.eBH e α) : ℝ≥0∞) 1) :=
  (ProbabilityTheory.isLeast_div_mul_max_card_eBH (e := e) hα₀ hα).isGLB.sInf_eq

/-- **An increasing transform** [WR22, §6.4]: a strictly increasing continuous
`φ : [0, ∞] → [0, ∞]` with `φ ∞ = ∞` and `φ 0 < 1`. The procedure `𝒢(φ)` rejects the `k*`
hypotheses with the largest e-values, for the largest `k` with `k * φ (e_[k]) / K ≥ 1`; it is
e-BH at level `1` applied to the transformed e-values `φ (e k)`. -/
structure IsIncreasingTransform (φ : ℝ≥0∞ → ℝ≥0∞) : Prop where
  strictMono : StrictMono φ
  continuous : Continuous φ
  map_top : φ ∞ = ∞
  map_zero_lt_one : φ 0 < 1

/-- **A decreasing transform** [WR22, §6.5]: a strictly decreasing continuous
`ψ : [0, 1] → [0, ∞]` with `ψ 0 = ∞`, here a function on `[0, ∞]` constrained on `[0, 1]`. The
procedure `𝒟(ψ)` rejects the `k*` hypotheses with the smallest p-values, for the largest `k` with
`ψ (p_(k)) ≥ K / k`; for p-values in `[0, 1]` it is e-BH at level `1` applied to `ψ (p k)`. -/
structure IsDecreasingTransform (ψ : ℝ≥0∞ → ℝ≥0∞) : Prop where
  strictAntiOn : StrictAntiOn ψ (Set.Icc 0 1)
  continuousOn : ContinuousOn ψ (Set.Icc 0 1)
  map_zero : ψ 0 = ∞

/-- **The inverse of a decreasing transform** [WR22, §6.5]: `ψ⁻¹ t = sup {x ∈ [0, 1] | t ≤ ψ x}`.
For a decreasing transform `ψ` and `ψ 1 ≤ t`, it is the unique `x ∈ [0, 1]` with `ψ x = t`; for
`t < ψ 1`, where the paper leaves `ψ⁻¹` undefined, it is `1`. -/
noncomputable def transformInv (ψ : ℝ≥0∞ → ℝ≥0∞) (t : ℝ≥0∞) : ℝ≥0∞ :=
  sSup {x | x ≤ 1 ∧ t ≤ ψ x}

end Wang2022False
