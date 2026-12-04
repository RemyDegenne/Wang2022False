/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.LeaveOneOut

/-!
# The BH procedure under independence

The equality case of [WR22, Theorem 1]: if each null p-value is uniform on `[0, 1]` and
independent of the other p-values, the BH procedure has false discovery rate exactly `K₀ * α / K`.
The paper asks for i.i.d. uniform null p-values under PRDS, which does not suffice (erratum E1).
It is a specialization of `ProbabilityTheory.lintegral_fdp_eBH_inv_eq_of_indepFun`, proved by the
leave-one-out argument of `Wang2022False.ForLMLExplore.EValues.MultipleTesting.LeaveOneOut`, which
holds for every level `α ≤ 1`.

## Main statements

* `Wang2022False.theorem_1_eq`: the equality.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι]

-- The statement is frozen by its comparator challenge, with its unused hypotheses.
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
/-- **The false discovery rate of BH for independent uniform null p-values** [WR22, Theorem 1],
corrected (erratum E1): if each p-value of a true null is uniform on `[0, 1]` and independent of
the other p-values, the BH procedure at level `α ∈ (0, 1)` has false discovery rate exactly
`K₀ * α / K`. The paper asks only for i.i.d. uniform null p-values, under PRDS; the equality then
fails when the non-null p-values depend on the null ones. The proof does not use `0 < α`, and the
uniformity of a null p-value already makes `P` a probability measure:
`ProbabilityTheory.lintegral_fdp_eBH_inv_eq_of_indepFun` holds for every level `α ≤ 1`. -/
@[nolint unusedArguments]
theorem theorem_1_eq {p : ι → Ω → ℝ≥0∞} (hp : ∀ k, Measurable (p k)) {N : Finset ι}
    (hunif : ∀ k ∈ N, ∀ t, P {ω | p k ω ≤ t} = min t 1)
    (hindep : ∀ k ∈ N, IndepFun (p k) (fun ω (j : {j // j ≠ k}) ↦ p j ω) P) {α : ℝ≥0∞}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∫⁻ ω, fdp N (eBH (fun k ↦ (p k ω)⁻¹) α) ∂P = #N * α / Fintype.card ι := by
  rw [mul_comm (#N : ℝ≥0∞)]
  exact lintegral_fdp_eBH_inv_eq_of_indepFun hp hindep hunif hα1.le

end Wang2022False
