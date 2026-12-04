/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs
public import LMLExplore.EValues.Calibrator

/-!
# PRDS for p-values and for e-values

[WR22, Fact 1]: calibrating PRDS p-values gives PRDS e-values, and inverting PRDS e-values gives
PRDS p-values. PRDS of p-values is LMLExplore's `ProbabilityTheory.IsPRDS`, PRDS of e-values is
`ProbabilityTheory.IsUpperPRDS`, and calibrators are LMLExplore's
`ProbabilityTheory.IsPToECalibrator`. Both are specializations of the general statements of
`Wang2022False.ForLMLExplore.EValues.MultipleTesting.UpperPRDS`: nonincreasing transforms of PRDS
p-values are PRDS e-values, and conversely for the inverses of PRDS e-values, under every measure.
The example of jointly Gaussian test statistics with nonnegative correlations, which the paper
quotes from the literature, is not formalized.

## Main statements

* `Wang2022False.fact_1_calibrator`: calibrated PRDS p-values are PRDS e-values.
* `Wang2022False.fact_1_inv`: the inverses of PRDS e-values are PRDS p-values.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

-- The statement is frozen by its comparator challenge, with its unused hypotheses.
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
/-- **Calibrated PRDS p-values are PRDS e-values** [WR22, Fact 1]: if the p-values `p` are PRDS on
`N` and each `f k` is a calibrator, then the e-values `f k (p k)` are PRDS on `N`. The proof uses
neither the measurability of the p-values nor that `P` is a probability measure, and calibrators
only through their monotonicity: `ProbabilityTheory.IsPRDS.isUpperPRDS_comp_antitone` states it
for nonincreasing transforms and every measure. -/
@[nolint unusedArguments]
theorem fact_1_calibrator {p : ι → Ω → ℝ≥0∞} (hp : ∀ k, Measurable (p k)) {N : Set ι}
    (hprds : IsPRDS p P N) {f : ι → ℝ≥0∞ → ℝ≥0∞} (hf : ∀ k, IsPToECalibrator (f k)) :
    IsUpperPRDS (fun k ω ↦ f k (p k ω)) P N :=
  hprds.isUpperPRDS_comp_antitone fun k ↦ (hf k).antitone

omit [IsProbabilityMeasure P] in
/-- **Inverted PRDS e-values are PRDS p-values** [WR22, Fact 1]: if the e-values `E` are PRDS on
`N`, then the p-values `1 / E k` are PRDS on `N`. This holds for any measure `P`. -/
theorem fact_1_inv {E : ι → Ω → ℝ≥0∞} {N : Set ι} (h : IsUpperPRDS E P N) :
    IsPRDS (fun k ω ↦ (E k ω)⁻¹) P N :=
  h.isPRDS_inv

end Wang2022False
