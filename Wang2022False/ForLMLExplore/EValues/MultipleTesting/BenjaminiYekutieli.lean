/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.Truncation

/-!
# The bound of Benjamini and Yekutieli

The Benjamini–Hochberg procedure at level `α` is e-BH at level `α` applied to the inverses
`1 / p k` of the p-values. Under arbitrary dependence, e-BH has false discovery rate at most
`(∑ k ∈ N, 𝔼[T (α * E k)]) / K` for the truncation `T` to its grid [WR22, Theorem 3]
(`ProbabilityTheory.lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation`). For a p-variable `p`,
`P (x ≤ α / p) ≤ α / x`, so that the layer-cake formula for `T` gives `𝔼[T (α / p)] ≤ α * ℓ_K`,
with `ℓ_K = ∑_{j=1}^K 1 / j`. Hence the Benjamini–Hochberg procedure applied to p-values whose
true nulls are p-variables, with any dependence, has false discovery rate at most
`ℓ_K * #N * α / K` [BY01, Theorem 1.3; WR22, Theorem 1].

## Main statements

* `ProbabilityTheory.IsPVar.measure_le_mul_inv_le`: the tail `P (x ≤ α / p) ≤ α / x` of a
  p-variable.
* `ProbabilityTheory.IsPVar.lintegral_eBHTruncation_mul_inv_le`: `𝔼[T (α / p)] ≤ α * ℓ_K` for a
  p-variable `p`.
* `ProbabilityTheory.lintegral_fdp_eBH_inv_le_of_isPVar`: the bound of Benjamini and Yekutieli on
  the false discovery rate of the Benjamini–Hochberg procedure under arbitrary dependence
  [BY01, Theorem 1.3; WR22, Theorem 1].

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
* [BY01] Y. Benjamini and D. Yekutieli, *The control of the false discovery rate in multiple
  testing under dependency*, Ann. Statist. 29 (2001).
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {K : ℕ} {x : ℝ≥0∞}

/-- **The tail of `α / p` for a p-variable** [WR22, §6.5]: for a p-variable `p` and
`x ∉ {0, ∞}`, `P (x ≤ α * p⁻¹) ≤ α / x`. -/
lemma IsPVar.measure_le_mul_inv_le {P : Measure Ω} {p : Ω → ℝ≥0∞} (hp : IsPVar p {P})
    (α : ℝ≥0∞) (hx₀ : x ≠ 0) (hx : x ≠ ∞) : P {ω | x ≤ α * (p ω)⁻¹} ≤ α / x := by
  have hsub : {ω | x ≤ α * (p ω)⁻¹} ⊆ {ω | p ω ≤ α / x} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    rcases eq_or_ne α ∞ with rfl | hα
    · simp [ENNReal.top_div_of_ne_top hx]
    rw [ENNReal.le_div_iff_mul_le (Or.inl hx₀) (Or.inl hx)]
    rcases eq_or_ne (p ω) 0 with h0 | h0
    · simp [h0]
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inr hα)] at hω
    rwa [mul_comm]
  exact (measure_mono hsub).trans (hp.measure_le_le P rfl (α / x))

/-- The terms of the layer-cake bound for p-variables: `K / (j * (j + 1)) * (α / (K / j))` is
`α / (j + 1)`. -/
private lemma div_mul_div_div (hK : K ≠ 0) {j : ℕ} (hj : 1 ≤ j) (α : ℝ≥0∞) :
    (K : ℝ≥0∞) / (j * (j + 1)) * (α / (K / j)) = α * ((j : ℝ≥0∞) + 1)⁻¹ := by
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hK
  have hj0 : (j : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl hj0) (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.mul_inv (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)), inv_inv]
  calc (K : ℝ≥0∞) * ((j : ℝ≥0∞)⁻¹ * ((j : ℝ≥0∞) + 1)⁻¹) * (α * ((K : ℝ≥0∞)⁻¹ * j))
      = ((K : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹) * ((j : ℝ≥0∞)⁻¹ * j) * (α * ((j : ℝ≥0∞) + 1)⁻¹) := by ring
    _ = α * ((j : ℝ≥0∞) + 1)⁻¹ := by
      rw [ENNReal.mul_inv_cancel hK0 (ENNReal.natCast_ne_top _),
        ENNReal.inv_mul_cancel hj0 (ENNReal.natCast_ne_top _), one_mul, one_mul]

/-- The harmonic number `ℓ_K = ∑_{j=1}^K 1 / j` is `1 + ∑_{j=1}^{K-1} 1 / (j + 1)`. -/
private lemma one_add_sum_Ico_inv_succ (hK : K ≠ 0) :
    1 + ∑ j ∈ Ico 1 K, ((j : ℝ≥0∞) + 1)⁻¹ = ∑ j ∈ Icc 1 K, (j : ℝ≥0∞)⁻¹ := by
  induction K, Nat.one_le_iff_ne_zero.2 hK using Nat.le_induction with
  | base => simp
  | succ K hK1 ih =>
    rw [sum_Ico_succ_top hK1, ← add_assoc, ih (Nat.one_le_iff_ne_zero.1 hK1),
      sum_Icc_succ_top (by omega), Nat.cast_add_one]

/-- **The expected truncation of `α / p` for a p-variable** [WR22, §6.5]: for a
p-variable `p` and every level `α`, `𝔼[T (α * p⁻¹)] ≤ α * ℓ_K`, with `ℓ_K = ∑_{j=1}^K 1 / j`. -/
lemma IsPVar.lintegral_eBHTruncation_mul_inv_le {P : Measure Ω} {p : Ω → ℝ≥0∞}
    (hp : IsPVar p {P}) (K : ℕ) (α : ℝ≥0∞) :
    ∫⁻ ω, eBHTruncation K (α * (p ω)⁻¹) ∂P ≤ α * ∑ j ∈ Icc 1 K, (j : ℝ≥0∞)⁻¹ := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hK
  have hpm := hp.measurable
  rw [lintegral_eBHTruncation hK (by fun_prop : Measurable fun ω ↦ α * (p ω)⁻¹).aemeasurable,
    ← one_add_sum_Ico_inv_succ hK, mul_add, mul_one, mul_sum]
  refine add_le_add (by simpa using hp.measure_le_mul_inv_le α one_ne_zero ENNReal.one_ne_top)
    (sum_le_sum fun j hj ↦ ?_)
  have hj1 := (mem_Ico.1 hj).1
  rw [← div_mul_div_div hK hj1 α]
  gcongr
  exact hp.measure_le_mul_inv_le α (ENNReal.div_ne_zero.2 ⟨hK0, ENNReal.natCast_ne_top _⟩)
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.2 (by omega)))

/-- **The bound of Benjamini and Yekutieli** [BY01, Theorem 1.3; WR22, Theorem 1]: if the
p-values of the true nulls `N` are p-variables, with any dependence, the Benjamini–Hochberg
procedure at level `α`, e-BH applied to the inverses of the p-values, has false discovery rate at
most `ℓ_K * #N * α / K`, with `ℓ_K = ∑_{j=1}^K 1 / j`. -/
lemma lintegral_fdp_eBH_inv_le_of_isPVar [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {p : ι → Ω → ℝ≥0∞} {N : Finset ι} (hpN : ∀ k ∈ N, IsPVar (p k) {P}) (α : ℝ≥0∞) :
    ∫⁻ ω, fdp N (eBH (fun k ↦ (p k ω)⁻¹) α) ∂P ≤
      (∑ j ∈ Icc 1 (Fintype.card ι), (j : ℝ≥0∞)⁻¹) * #N * α / Fintype.card ι := by
  refine (lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation
    (fun k hk ↦ (hpN k hk).measurable.inv.aemeasurable) α).trans ?_
  gcongr
  calc ∑ k ∈ N, ∫⁻ ω, eBHTruncation (Fintype.card ι) (α * (p k ω)⁻¹) ∂P
      ≤ ∑ _k ∈ N, α * ∑ j ∈ Icc 1 (Fintype.card ι), (j : ℝ≥0∞)⁻¹ :=
        sum_le_sum fun k hk ↦ (hpN k hk).lintegral_eBHTruncation_mul_inv_le _ α
    _ = (∑ j ∈ Icc 1 (Fintype.card ι), (j : ℝ≥0∞)⁻¹) * #N * α := by
        rw [sum_const, nsmul_eq_mul]
        ring

end ProbabilityTheory
