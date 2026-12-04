/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# e-BH applied to transformed p-values

[WR22, Proposition 4]: for a decreasing transform `ψ`, the procedure `𝒟(ψ)`, e-BH at level `1`
applied to `ψ (p k)`, has false discovery rate at most `K₀ * y_ψ / K` for arbitrary p-values
[WR22, (27)], and at most `K₀ * z_ψ / K` for PRDS p-values [WR22, (28)], in
`Wang2022False.WR2022.Proposition4Prds`.

The proof is the bound of `ProbabilityTheory.lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation`
at level `1` [WR22, Theorem 3], with the layer-cake formula
`ProbabilityTheory.lintegral_eBHTruncation` and `P (t ≤ ψ (p k)) ≤ P (p k ≤ ψ⁻¹ t) ≤ ψ⁻¹ t`.

## Main statements

* `Wang2022False.proposition_4`: arbitrary dependence.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The FDR of `𝒟(ψ)` under arbitrary dependence** [WR22, Proposition 4]: for p-values in
`[0, 1]` whose true nulls are p-variables and a decreasing transform `ψ`, the procedure `𝒟(ψ)`
has false discovery rate at most `K₀ / K * y_ψ`, with
`y_ψ = ψ⁻¹ 1 + ∑_{j=1}^{K-1} K / (j * (j + 1)) * ψ⁻¹ (K / j)` [WR22, (27)]. The proof uses
of `ψ` only its continuity on `[0, 1]`, for measurability, and it does not use the measurability
of the p-values of the false nulls and that `P` is a probability measure. -/
theorem proposition_4 [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {p : ι → Ω → ℝ≥0∞}
    (_hp : ∀ k, Measurable (p k)) (hp1 : ∀ k ω, p k ω ≤ 1)
    {N : Finset ι} (hpN : ∀ k ∈ N, IsPVar (p k) {P}) {ψ : ℝ≥0∞ → ℝ≥0∞}
    (hψ : IsDecreasingTransform ψ) :
    ∫⁻ ω, fdp N (eBH (fun k ↦ ψ (p k ω)) 1) ∂P ≤
      #N / Fintype.card ι * (transformInv ψ 1 + ∑ j ∈ Ico 1 (Fintype.card ι),
        (Fintype.card ι : ℝ≥0∞) / (j * (j + 1)) * transformInv ψ (Fintype.card ι / j)) := by
  -- `ψ ∘ p k` is measurable, since `ψ` is continuous on `[0, 1]` and `p k ≤ 1`.
  have hψm : Measurable fun x ↦ ψ (min x 1) :=
    (hψ.continuousOn.comp_continuous (continuous_id.min continuous_const) fun x ↦
      ⟨zero_le, min_le_right _ _⟩).measurable
  have hψp (k : ι) (hk : k ∈ N) : Measurable fun ω ↦ ψ (p k ω) := by
    have h : (fun ω ↦ ψ (p k ω)) = fun ω ↦ ψ (min (p k ω) 1) :=
      funext fun ω ↦ by rw [min_eq_left (hp1 k ω)]
    exact h ▸ hψm.comp (hpN k hk).measurable
  -- The tails of `ψ (p k)` are bounded by the inverse of `ψ`.
  have htail (k : ι) (hk : k ∈ N) (t : ℝ≥0∞) : P {ω | t ≤ ψ (p k ω)} ≤ transformInv ψ t := by
    have hsub : {ω | t ≤ ψ (p k ω)} ⊆ {ω | p k ω ≤ transformInv ψ t} := fun ω hω ↦
      le_sSup (s := {x | x ≤ 1 ∧ t ≤ ψ x}) ⟨hp1 k ω, hω⟩
    exact (measure_mono hsub).trans ((hpN k hk).measure_le_le P rfl _)
  refine (lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation (E := fun k ω ↦ ψ (p k ω))
    (fun k hk ↦ (hψp k hk).aemeasurable) 1).trans ?_
  simp_rw [one_mul]
  rcases eq_or_ne (Fintype.card ι) 0 with hK | hK
  · simp [hK]
  calc (∑ k ∈ N, ∫⁻ ω, eBHTruncation (Fintype.card ι) (ψ (p k ω)) ∂P) / Fintype.card ι
      ≤ (∑ _k ∈ N, (transformInv ψ 1 + ∑ j ∈ Ico 1 (Fintype.card ι),
          (Fintype.card ι : ℝ≥0∞) / (j * (j + 1)) * transformInv ψ (Fintype.card ι / j))) /
            Fintype.card ι := by
        gcongr with k hk
        rw [lintegral_eBHTruncation hK (hψp k hk).aemeasurable]
        exact add_le_add (htail k hk 1) (sum_le_sum fun j _ ↦ by gcongr; exact htail k hk _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, ENNReal.mul_div_right_comm]

end Wang2022False
