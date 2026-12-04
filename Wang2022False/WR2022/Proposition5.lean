/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# A weak optimality of BH

[WR22, Proposition 5]: if `𝒟(ψ)` controls the false discovery rate at level `α` for all
configurations of PRDS p-values, then `ψ⁻¹ 1 ≤ α`, and under [WR22, (29)] `𝒟(ψ)` rejects no
more than the BH procedure `𝒟(α)`.

The first claim comes from identical uniform p-values on the unit interval, all of true nulls:
they are PRDS (`ProbabilityTheory.isPRDS_of_monotone`), and `𝒟(ψ)` rejects every hypothesis as
soon as the common p-value is at most `ψ⁻¹ 1`. The second is a comparison of thresholds: a
hypothesis rejected by `𝒟(ψ)` with `R` rejections has `ψ (p k) ≥ K / R`, hence
`p k ≤ ψ⁻¹ (K / R) ≤ α * R / K` by [WR22, (29)], and the rejection set of `𝒟(ψ)` is
self-consistent for BH.

## Main statements

* `Wang2022False.proposition_5`: [WR22, Proposition 5].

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

/-- The identity of the unit interval, as a p-value, is uniform on `[0, 1]`. -/
private lemma volume_ofReal_le (t : ℝ≥0∞) :
    volume {ω : unitInterval | ENNReal.ofReal ω ≤ t} = min t 1 := by
  rcases le_or_gt 1 t with ht | ht
  · have : {ω : unitInterval | ENNReal.ofReal ω ≤ t} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ (ENNReal.ofReal_le_one.2 ω.property.2).trans ht
    rw [min_eq_right ht, this, measure_univ]
  have ht' : t ≠ ∞ := (ht.trans ENNReal.one_lt_top).ne
  have hmem : t.toReal ∈ unitInterval :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ht.le)⟩
  have hset : {ω : unitInterval | ENNReal.ofReal ω ≤ t} = Set.Iic ⟨t.toReal, hmem⟩ := by
    ext ω
    simp [ENNReal.ofReal_le_iff_le_toReal ht', ← Subtype.coe_le_coe]
  rw [hset, unitInterval.volume_Iic, min_eq_left ht.le, ENNReal.ofReal_toReal ht']

-- The statement is frozen by its comparator challenge, with its unused hypotheses.
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
/-- **A weak optimality of BH** [WR22, Proposition 5]: let `ψ` be a decreasing transform and
`α ∈ (0, 1)`. If `𝒟(ψ)` has false discovery rate at most `α` for all configurations of PRDS
p-values in `[0, 1]`, then `ψ⁻¹ 1 ≤ α`; if moreover `t ↦ t * ψ⁻¹ t` is nonincreasing on `[1, ∞)`
[WR22, (29)], then `𝒟(ψ) ⊆ 𝒟(α)` at every vector of p-values in `[0, 1]`. The proof uses only
that `ψ` is nonincreasing on `[0, 1]`, neither its continuity nor `ψ 0 = ∞`, and not `α < 1`. -/
@[nolint unusedArguments]
theorem proposition_5 [Nonempty ι] {ψ : ℝ≥0∞ → ℝ≥0∞} (hψ : IsDecreasingTransform ψ)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1)
    (hFDR : ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (p : ι → Ω' → ℝ≥0∞) (N : Finset ι), (∀ k, Measurable (p k)) → (∀ k ω, p k ω ≤ 1) →
      (∀ k ∈ N, IsPVar (p k) {P'}) → IsPRDS p P' N →
      ∫⁻ ω, fdp N (eBH (fun k ↦ ψ (p k ω)) 1) ∂P' ≤ α) :
    transformInv ψ 1 ≤ α ∧
      (AntitoneOn (fun t ↦ t * transformInv ψ t) (Set.Ici 1) →
        ∀ p : ι → ℝ≥0∞, (∀ k, p k ≤ 1) → eBH (fun k ↦ ψ (p k)) 1 ⊆ eBH (fun k ↦ (p k)⁻¹) α) := by
  have hK₀ : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hK : (Fintype.card ι : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  -- `ψ⁻¹ 1 ≤ α`: identical uniform p-values `U`, all of true nulls, are PRDS, and `𝒟(ψ)` rejects
  -- every hypothesis when `U ≤ x`, for every `x ∈ [0, 1]` with `1 ≤ ψ x`.
  have h₁ : transformInv ψ 1 ≤ α := by
    refine sSup_le fun x ⟨hx₁, hψx⟩ ↦ ?_
    set U : unitInterval → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ω with hU_def
    have hU : Measurable U := ENNReal.measurable_ofReal.comp measurable_subtypeVal
    have hU₁ (ω : unitInterval) : U ω ≤ 1 := ENNReal.ofReal_le_one.2 ω.property.2
    have hF := hFDR unitInterval volume (fun _ ↦ U) univ (fun _ ↦ hU) (fun _ ↦ hU₁)
      (fun _ _ ↦ ⟨hU, fun P' hP' t ↦ hP' ▸ (volume_ofReal_le t).trans_le (min_le_left _ _)⟩)
      (isPRDS_of_monotone (X := U) (g := fun _ ↦ id) (fun _ ↦ monotone_id) fun _ _ ↦ hU)
    have hxU : MeasurableSet {ω | U ω ≤ x} := measurableSet_le hU measurable_const
    calc x = volume {ω | U ω ≤ x} := by rw [volume_ofReal_le, min_eq_left hx₁]
      _ = ∫⁻ ω, {ω | U ω ≤ x}.indicator 1 ω := (lintegral_indicator_one hxU).symm
      _ ≤ ∫⁻ ω, fdp (univ : Finset ι) (eBH (fun _ ↦ ψ (U ω)) 1) := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ {ω | U ω ≤ x}
        · rw [Set.indicator_of_mem hω, Pi.one_apply]
          have hψU : 1 ≤ ψ (U ω) := hψx.trans (hψ.strictAntiOn.antitoneOn
            ⟨zero_le, hU₁ ω⟩ ⟨zero_le, hx₁⟩ hω)
          have hR : eBH (fun _ : ι ↦ ψ (U ω)) 1 = univ :=
            univ_subset_iff.1 (IsSelfConsistent.subset_eBH (isSelfConsistent_iff.2 fun _ _ ↦ by
              rw [one_mul, card_univ]
              exact le_mul_of_one_le_right' hψU))
          rw [hR, fdp_def, univ_inter, card_univ,
            max_eq_left (Nat.one_le_cast.2 Fintype.card_pos), ENNReal.div_self hK₀ hK]
        · rw [Set.indicator_of_notMem hω]
          exact zero_le
      _ ≤ α := hF
  refine ⟨h₁, fun h29 p hp k hk ↦ ?_⟩
  -- The rejection set `R` of `𝒟(ψ)` is self-consistent for BH at level `α`.
  set R := eBH (fun k ↦ ψ (p k)) 1
  refine IsSelfConsistent.subset_eBH (isSelfConsistent_iff.2 fun j hj ↦ ?_) hk
  have hR₀ : (#R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero_of_mem hj)
  have hR : (#R : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  -- With `t = K / #R ≥ 1`, `ψ (p j) ≥ t`, so `p j ≤ ψ⁻¹ t` and `t * p j ≤ t * ψ⁻¹ t ≤ ψ⁻¹ 1 ≤ α`.
  have ht : (Fintype.card ι : ℝ≥0∞) / #R ≤ ψ (p j) := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [mul_comm]
    simpa [one_mul] using isSelfConsistent_iff.1 (isSelfConsistent_eBH (e := fun k ↦ ψ (p k))
      (α := 1)) j hj
  have ht₁ : 1 ≤ (Fintype.card ι : ℝ≥0∞) / #R := by
    rw [ENNReal.le_div_iff_mul_le (.inl hR₀) (.inl hR), one_mul]
    exact Nat.cast_le.2 (card_le_univ R)
  have hpj : p j ≤ transformInv ψ (Fintype.card ι / #R) := le_sSup ⟨hp j, ht⟩
  have hkey : (Fintype.card ι : ℝ≥0∞) / #R * p j ≤ α :=
    calc (Fintype.card ι : ℝ≥0∞) / #R * p j
        ≤ Fintype.card ι / #R * transformInv ψ (Fintype.card ι / #R) := by gcongr
      _ ≤ 1 * transformInv ψ 1 := h29 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht₁) ht₁
      _ ≤ α := by rwa [one_mul]
  rcases eq_or_ne (p j) 0 with h0 | h0
  · rw [h0, ENNReal.inv_zero, ENNReal.mul_top (mul_ne_zero hα0.ne' hR₀)]
    exact le_top
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl h0)
    (.inl (ne_top_of_le_ne_top ENNReal.one_ne_top (hp j)))]
  calc (Fintype.card ι : ℝ≥0∞) * p j = Fintype.card ι / #R * p j * #R := by
        rw [mul_right_comm, ENNReal.div_mul_cancel hR₀ hR]
    _ ≤ α * #R := by gcongr

end Wang2022False
