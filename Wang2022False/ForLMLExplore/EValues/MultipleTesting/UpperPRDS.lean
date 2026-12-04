/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.PRDS

/-!
# Positive regression dependence for e-values

E-values `E : ι → Ω → ℝ≥0∞` are positively regression dependent on a set `N` of hypotheses
(`ProbabilityTheory.IsUpperPRDS`) when, for every `i ∈ N` and every measurable lower set `D` of
vectors of e-values, the conditional probability `P (E ∈ D ∣ t ≤ E i)` is nonincreasing in `t`
[WR22, §3]. This is the PRDS condition of p-values (`ProbabilityTheory.IsPRDS`), flipped: it
conditions on the upper tails `t ≤ E i` of the e-value rather than on the lower tails `p i ≤ s`
of a p-value, and the e-values are PRDS exactly when the p-values `1 / E i` are [WR22, Fact 1].
Conditional probabilities on null events are avoided by stating the condition with
cross-multiplied products, as `ProbabilityTheory.IsPRDS` does. [WR22, §3] asks for `t < ∞`; for a
finite measure, the case `t = ∞` follows from it by continuity from above.

## Main definitions

* `ProbabilityTheory.IsUpperPRDS E P N`: the e-values `E` are PRDS on the hypotheses `N` under
  `P`.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Positive regression dependence of e-values** [WR22, §3]: for every `i ∈ N` and every
measurable lower set `D` of vectors of e-values, `P (E ∈ D ∣ t ≤ E i)` is nonincreasing in `t`,
in the cross-multiplied form `P (E ∈ D, t ≤ E i) * P (s ≤ E i) ≤ P (E ∈ D, s ≤ E i) * P (t ≤ E i)`
for `s ≤ t`. -/
def IsUpperPRDS (E : ι → Ω → ℝ≥0∞) (P : Measure Ω) (N : Set ι) : Prop :=
  ∀ i ∈ N, ∀ D : Set (ι → ℝ≥0∞), MeasurableSet D → IsLowerSet D → ∀ ⦃s t : ℝ≥0∞⦄, s ≤ t →
    P ({ω | (E · ω) ∈ D} ∩ {ω | t ≤ E i ω}) * P {ω | s ≤ E i ω} ≤
      P ({ω | (E · ω) ∈ D} ∩ {ω | s ≤ E i ω}) * P {ω | t ≤ E i ω}

theorem isUpperPRDS_iff {E : ι → Ω → ℝ≥0∞} {P : Measure Ω} {N : Set ι} :
    IsUpperPRDS E P N ↔
      ∀ i ∈ N, ∀ D : Set (ι → ℝ≥0∞), MeasurableSet D → IsLowerSet D → ∀ ⦃s t : ℝ≥0∞⦄, s ≤ t →
        P ({ω | (E · ω) ∈ D} ∩ {ω | t ≤ E i ω}) * P {ω | s ≤ E i ω} ≤
          P ({ω | (E · ω) ∈ D} ∩ {ω | s ≤ E i ω}) * P {ω | t ≤ E i ω} :=
  Iff.rfl

end ProbabilityTheory
