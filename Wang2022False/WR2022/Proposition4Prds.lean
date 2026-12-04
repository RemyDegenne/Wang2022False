/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs
public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.UpperPRDSFDR

/-!
# e-BH applied to transformed PRDS p-values

The PRDS case of [WR22, Proposition 4]: for a decreasing transform `ψ`, the procedure `𝒟(ψ)`, e-BH
at level `1` applied to `ψ (p k)`, has false discovery rate at most `K₀ * z_ψ / K` for PRDS
p-values [WR22, (28)]. The case of arbitrary dependence is in `Wang2022False.WR2022.Proposition4`.

## Main statements

* `Wang2022False.proposition_4_prds`: PRDS p-values.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The FDR of `𝒟(ψ)` under PRDS** [WR22, Proposition 4]: if moreover the p-values are PRDS on
the true nulls, `𝒟(ψ)` has false discovery rate at most `K₀ / K * z_ψ`, with
`z_ψ = max_{t ∈ K / 𝒦} t * ψ⁻¹ t` [WR22, (28)]. The e-values `ψ (p k)` are PRDS, as nonincreasing
transforms of PRDS p-values in `[0, 1]` (`ProbabilityTheory.IsPRDS.isUpperPRDS_comp_antitone`),
and the bound of [WR22, Theorem 4] at level `1` applies, with `P (t ≤ ψ (p k)) ≤ ψ⁻¹ t`. The proof
uses of `ψ` only that it is nonincreasing on `[0, 1]`, and not that `P` is a probability
measure. -/
@[nolint unusedArguments]
theorem proposition_4_prds [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {p : ι → Ω → ℝ≥0∞} (hp : ∀ k, Measurable (p k)) (hp1 : ∀ k ω, p k ω ≤ 1) {N : Finset ι}
    (hpN : ∀ k ∈ N, IsPVar (p k) {P}) (hprds : IsPRDS p P N) {ψ : ℝ≥0∞ → ℝ≥0∞}
    (hψ : IsDecreasingTransform ψ) :
    ∫⁻ ω, fdp N (eBH (fun k ↦ ψ (p k ω)) 1) ∂P ≤
      #N / Fintype.card ι * ⨆ j ∈ Icc 1 (Fintype.card ι),
        (Fintype.card ι : ℝ≥0∞) / j * transformInv ψ (Fintype.card ι / j) := by
  -- `ψ (p k) = ψ (min (p k) 1)`, a nonincreasing function of `p k`, since `p k ≤ 1`.
  have hψ' : Antitone fun x ↦ ψ (min x 1) := fun x y hxy ↦
    hψ.strictAntiOn.antitoneOn ⟨zero_le, min_le_right _ _⟩ ⟨zero_le, min_le_right _ _⟩
      (min_le_min hxy le_rfl)
  have hψp : (fun k ω ↦ ψ (p k ω)) = fun k ω ↦ ψ (min (p k ω) 1) :=
    funext fun k ↦ funext fun ω ↦ by rw [min_eq_left (hp1 k ω)]
  have hprds' : IsUpperPRDS (fun k ω ↦ ψ (p k ω)) P N :=
    hψp ▸ hprds.isUpperPRDS_comp_antitone fun _ ↦ hψ'
  have hm (k : ι) : Measurable fun ω ↦ ψ (p k ω) := by
    have h : (fun ω ↦ ψ (p k ω)) = fun ω ↦ ψ (min (p k ω) 1) := congr_fun hψp k
    exact h ▸ hψ'.measurable.comp (hp k)
  -- The tails of `ψ (p k)` are bounded by the inverse of `ψ`.
  have htail (k : ι) (hk : k ∈ N) (t : ℝ≥0∞) : P {ω | t ≤ ψ (p k ω)} ≤ transformInv ψ t := by
    have hsub : {ω | t ≤ ψ (p k ω)} ⊆ {ω | p k ω ≤ transformInv ψ t} := fun ω hω ↦
      le_sSup (s := {x | x ≤ 1 ∧ t ≤ ψ x}) ⟨hp1 k ω, hω⟩
    exact (measure_mono hsub).trans ((hpN k hk).measure_le_le P rfl _)
  refine (hprds'.lintegral_fdp_eBH_le hm 1).trans ?_
  simp_rw [one_mul]
  calc (∑ k ∈ N, ⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
        P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ ψ (p k ω)}) / Fintype.card ι
      ≤ (∑ _k ∈ N, ⨆ j ∈ Icc 1 (Fintype.card ι),
          (Fintype.card ι : ℝ≥0∞) / j * transformInv ψ (Fintype.card ι / j)) /
            Fintype.card ι := by
        gcongr with k hk
        exact htail k hk _
    _ = _ := by rw [sum_const, nsmul_eq_mul, ENNReal.mul_div_right_comm]

end Wang2022False
