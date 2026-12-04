/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# Sharpness of the FDR bound of e-BH

[WR22, Example 4]: the bound `K₀ * α / K` of [WR22, Theorems 2 and 3] on the false discovery
rate of e-BH under arbitrary dependence is attained: by e-values of the true nulls all equal to
`K / (K₀ * α)` on an event of probability `α * K₀ / K` and `0` elsewhere, and e-values `0` for
the other hypotheses.

## Main statements

* `Wang2022False.example_4`: the e-values and the false discovery rate of e-BH.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The FDR bound of e-BH is sharp** [WR22, Example 4]: let `N` be a nonempty set of true nulls,
`α ∈ (0, 1)` and `A` an event of probability `α * K₀ / K`. The e-values `E k = K / (K₀ * α) * 𝟙_A`
for `k ∈ N` and `E k = 0` otherwise are e-values for the true nulls, and e-BH at level `α`
applied to them has false discovery rate exactly `α * K₀ / K`. The proof does not use that `P` is
a probability measure: on `A`, the e-values are the universal compound e-values of `N`, so e-BH
rejects exactly `N`; off `A`, it rejects nothing. -/
@[nolint unusedArguments]
theorem example_4 [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {N : Finset ι}
    (hN : N.Nonempty) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1)
    {A : Set Ω} (hA : MeasurableSet A) (hPA : P A = α * #N / Fintype.card ι)
    {E : ι → Ω → ℝ≥0∞} (hEN : ∀ k ∈ N, E k = A.indicator fun _ ↦ Fintype.card ι / (#N * α))
    (hE : ∀ k ∉ N, E k = 0) :
    (∀ k ∈ N, ∫⁻ ω, E k ω ∂P = 1) ∧
      ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P = α * #N / Fintype.card ι := by
  classical
  obtain ⟨i, hi⟩ := hN
  have : Nonempty ι := ⟨i⟩
  have hK : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hN0 : (#N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero_of_mem hi)
  -- On `A`, the e-values are the universal compound e-values of `N`; off `A`, those of `∅`.
  have hEω (ω : Ω) : (E · ω) = universalEValue α (if ω ∈ A then N else ∅) := by
    ext k
    by_cases hk : k ∈ N
    · rw [hEN k hk]
      by_cases hω : ω ∈ A <;> simp [hω, hk, mul_comm]
    · rw [hE k hk]
      by_cases hω : ω ∈ A <;> simp [hω, hk]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hc : (#N : ℝ≥0∞) * α ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hα1.ne_top
    rw [hEN k hk, lintegral_indicator_const hA, hPA, mul_comm α, ← mul_div_assoc,
      ENNReal.div_mul_cancel (mul_ne_zero hN0 hα0.ne') hc,
      ENNReal.div_self hK (ENNReal.natCast_ne_top _)]
  · -- e-BH rejects exactly `N` on `A`, and nothing off `A`.
    have h (ω : Ω) : fdp N (eBH (E · ω) α) = A.indicator 1 ω := by
      rw [hEω, eBH_universalEValue hα0.ne' hα1.ne_top]
      by_cases hω : ω ∈ A
      · simp only [hω, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply, fdp_def, inter_self]
        rw [max_eq_left (Nat.one_le_cast.2 (card_pos.2 ⟨i, hi⟩)),
          ENNReal.div_self hN0 (ENNReal.natCast_ne_top _)]
      · simp [hω]
    simp_rw [h]
    rw [lintegral_indicator_one hA, hPA]

end Wang2022False
