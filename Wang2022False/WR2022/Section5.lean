/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs

/-!
# Post-selection, weighted and approximate e-BH

Three claims of [WR22, §5] that follow from the self-consistency of the procedures:

* `Wang2022False.section_5_1_postSelection`: e-BH run on a data-dependent subset `S` of the
  hypotheses, at the level `α * #S / K`, controls the false discovery rate at `α * K₀ / K`
  [WR22, §5.1].
* `Wang2022False.section_5_2_weighted`: e-BH applied to the weighted e-values `w k * E k`, for
  weights summing to `K`, controls the false discovery rate at `α` [WR22, §5.2].
* `Wang2022False.section_5_2_approximate`: e-BH applied to approximate e-values, with
  `𝔼[E k] ≤ 1 + ε k`, has false discovery rate at most `α / K * (K₀ + ∑ ε k)` [WR22, §5.2].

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

omit [IsProbabilityMeasure P] in
/-- **Post-selection e-BH** [WR22, §5.1]: for any data-dependent set `S ω` of hypotheses, e-BH run
on the hypotheses of `S ω` at the amended level `α * #(S ω) / K` has false discovery rate at most
`α * K₀ / K`, whatever the dependence of the e-values and the selection. It holds for every
measure `P` and every level `α ∈ [0, ∞]`. -/
theorem section_5_1_postSelection {E : ι → Ω → ℝ≥0∞} (hE : ∀ k, Measurable (E k))
    {N : Finset ι} (hEN : ∀ k ∈ N, ∫⁻ ω, E k ω ∂P ≤ 1) (α : ℝ≥0∞) (S : Ω → Finset ι) :
    ∫⁻ ω, fdp N ((eBH (fun i : S ω ↦ E i ω) (α * #(S ω) / Fintype.card ι)).map
      (Function.Embedding.subtype _)) ∂P ≤ α * #N / Fintype.card ι := by
  refine (lintegral_fdp_le_of_isSelfConsistent (α := α) (fun k ↦ (hE k).aemeasurable)
    (fun ω ↦ isSelfConsistent_iff.2 fun i hi ↦ ?_) N).trans ?_
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    have h := isSelfConsistent_iff.1 (isSelfConsistent_eBH (e := fun i : S ω ↦ E i ω)
      (α := α * #(S ω) / Fintype.card ι)) j hj
    rw [Finset.card_map]
    simp only [Fintype.card_coe] at h
    have : Nonempty ι := ⟨j.val⟩
    have hc0 : (#(S ω) : ℝ≥0∞) ≠ 0 := by
      simpa using (Finset.card_pos.2 ⟨j.val, j.property⟩).ne'
    have hK0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp
    have hrw : α * #(S ω) / Fintype.card ι *
        #(eBH (fun i : S ω ↦ E i ω) (α * #(S ω) / Fintype.card ι)) * E j ω =
        #(S ω) * (α * #(eBH (fun i : S ω ↦ E i ω) (α * #(S ω) / Fintype.card ι)) * E j ω) /
          Fintype.card ι := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    rw [hrw, ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _))] at h
    exact (ENNReal.mul_le_mul_iff_right hc0 (ENNReal.natCast_ne_top _)).1 h
  · gcongr
    exact (Finset.sum_le_sum hEN).trans_eq (by simp)

omit [IsProbabilityMeasure P] in
/-- **Weighted e-BH** [WR22, §5.2]: for weights `w k` summing to `K`, e-BH at level `α` applied to
the weighted e-values `w k * E k` has false discovery rate at most `α`, whatever the dependence.
It holds for every measure `P` and every level `α ∈ [0, ∞]`. -/
theorem section_5_2_weighted {E : ι → Ω → ℝ≥0∞} (hE : ∀ k, Measurable (E k)) {N : Finset ι}
    (hEN : ∀ k ∈ N, ∫⁻ ω, E k ω ∂P ≤ 1) (α : ℝ≥0∞) {w : ι → ℝ≥0∞} (hw : ∑ k, w k = Fintype.card ι) :
    ∫⁻ ω, fdp N (eBH (fun k ↦ w k * E k ω) α) ∂P ≤ α := by
  refine (lintegral_fdp_le_of_isSelfConsistent (fun k ↦ ((hE k).const_mul (w k)).aemeasurable)
    (fun _ ↦ isSelfConsistent_eBH) N).trans (ENNReal.div_le_of_le_mul ?_)
  gcongr
  calc ∑ k ∈ N, ∫⁻ ω, w k * E k ω ∂P ≤ ∑ k ∈ N, w k := Finset.sum_le_sum fun k hk ↦ by
        rw [lintegral_const_mul _ (hE k)]
        exact mul_le_of_le_one_right' (hEN k hk)
    _ ≤ ∑ k, w k := Finset.sum_le_sum_of_subset (Finset.subset_univ N)
    _ = Fintype.card ι := hw

omit [IsProbabilityMeasure P] in
/-- **Approximate e-values** [WR22, §5.2]: if `𝔼[E k] ≤ 1 + ε k` for the true nulls, e-BH at level
`α` has false discovery rate at most `α / K * (K₀ + ∑_{k ∈ N} ε k)`, which is at most
`α * (1 + max_{k ∈ N} ε k)`. It holds for every measure `P` and every level `α ∈ [0, ∞]`. -/
theorem section_5_2_approximate {E : ι → Ω → ℝ≥0∞} (hE : ∀ k, Measurable (E k)) {N : Finset ι}
    {ε : ι → ℝ≥0∞} (hEN : ∀ k ∈ N, ∫⁻ ω, E k ω ∂P ≤ 1 + ε k) (α : ℝ≥0∞) :
    ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P ≤ α / Fintype.card ι * (#N + ∑ k ∈ N, ε k) ∧
      α / Fintype.card ι * (#N + ∑ k ∈ N, ε k) ≤ α * (1 + ⨆ k ∈ N, ε k) := by
  refine ⟨(lintegral_fdp_le_of_isSelfConsistent (fun k ↦ (hE k).aemeasurable)
    (fun _ ↦ isSelfConsistent_eBH) N).trans ?_, ?_⟩
  · rw [← ENNReal.mul_div_right_comm]
    gcongr
    calc ∑ k ∈ N, ∫⁻ ω, E k ω ∂P ≤ ∑ k ∈ N, (1 + ε k) := Finset.sum_le_sum hEN
      _ = #N + ∑ k ∈ N, ε k := by simp [Finset.sum_add_distrib]
  · have hsum : #N + ∑ k ∈ N, ε k ≤ #N * (1 + ⨆ k ∈ N, ε k) := by
      rw [mul_add, mul_one]
      gcongr
      calc ∑ k ∈ N, ε k ≤ ∑ _k ∈ N, ⨆ k ∈ N, ε k :=
            Finset.sum_le_sum fun k hk ↦ le_iSup₂ (f := fun k (_ : k ∈ N) ↦ ε k) k hk
        _ = #N * ⨆ k ∈ N, ε k := by simp
    rcases N.eq_empty_or_nonempty with rfl | hN
    · simp
    have hK : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
      have := hN.card_pos.trans_le N.card_le_univ
      exact_mod_cast this.ne'
    calc α / Fintype.card ι * (#N + ∑ k ∈ N, ε k)
        ≤ α / Fintype.card ι * (#N * (1 + ⨆ k ∈ N, ε k)) := by gcongr
      _ = α * (#N / Fintype.card ι) * (1 + ⨆ k ∈ N, ε k) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ ≤ α * 1 * (1 + ⨆ k ∈ N, ε k) := by
          gcongr
          exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast N.card_le_univ)
      _ = α * (1 + ⨆ k ∈ N, ε k) := by rw [mul_one]

end Wang2022False
