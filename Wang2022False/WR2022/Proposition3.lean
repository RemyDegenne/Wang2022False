/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# The best boosting factor under PRDS

[WR22, Proposition 3]: for a continuously distributed e-value `E` whose tail function satisfies
[WR22, (23)], `b = (α * q_{1-α}(E))⁻¹` is the largest boosting factor satisfying [WR22, (8)],
with `q_{1-α}(E) = inf {t | P (E ≤ t) ≥ 1 - α}` the left `(1 - α)`-quantile.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι]

/-- **The best boosting factor under PRDS** [WR22, Proposition 3]: let `E` be continuously
distributed, `α ∈ (0, 1)` and `q = inf {t | P (E ≤ t) ≥ 1 - α}`. If `t ↦ t * P (E ≥ t)` is
nonincreasing on `[q, ∞)` [WR22, (23)], then `(α * q)⁻¹` is the largest `b` with
`max_{x ∈ K / 𝒦} x * P (α * b * E ≥ x) ≤ α` [WR22, (8)]. The paper asks `E` to be a null
e-value; the proof does not use it. -/
theorem proposition_3 [Nonempty ι] {E : Ω → ℝ≥0∞} (hE : Measurable E)
    (hcont : ∀ t, P {ω | E ω = t} = 0) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1)
    (hcond : AntitoneOn (fun t ↦ t * P {ω | t ≤ E ω})
      (Set.Ici (sInf {t | 1 - α ≤ P {ω | E ω ≤ t}}))) :
    IsGreatest {b : ℝ≥0∞ | ⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
        P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * b * E ω} ≤ α}
      (α * sInf {t | 1 - α ≤ P {ω | E ω ≤ t}})⁻¹ := by
  sorry

end Wang2022False
