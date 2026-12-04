/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs
public import Wang2022False.ForLMLExplore.EValues.PVariable

/-!
# The best boosting factor under PRDS

[WR22, Proposition 3]: for a continuously distributed e-value `E` whose tail function satisfies
[WR22, (23)], `b = (α * q_{1-α}(E))⁻¹` is the largest boosting factor satisfying [WR22, (8)],
with `q_{1-α}(E) = inf {t | P (E ≤ t) ≥ 1 - α}` the left `(1 - α)`-quantile.

As `E` has no atom, `0 < q < ∞` and `P (q ≤ E) ≤ α`, the quantile being attained
(`ProbabilityTheory.le_measure_le_sInf`). For `x ≥ 1`, [WR22, (23)] gives
`x * P (α * b * E ≥ x) = x * P (E ≥ x * q) ≤ P (E ≥ q) ≤ α` at `b = (α * q)⁻¹`; for a larger `b`,
`P (α * b * E ≥ 1) ≥ P (E > (α * b)⁻¹) > α`, as `(α * b)⁻¹ < q`.

## Main statements

* `Wang2022False.proposition_3`: the best boosting factor.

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
  set q := sInf {t | 1 - α ≤ P {ω | E ω ≤ t}}
  have hαtop : α ≠ ∞ := hα1.ne_top
  have hα1' : 0 < 1 - α := tsub_pos_of_lt hα1
  have hqS : 1 - α ≤ P {ω | E ω ≤ q} := le_measure_le_sInf hE (by simp)
  -- `q ≠ 0`: `E` has no atom at `0`
  have hq0 : q ≠ 0 := by
    intro h
    have : P {ω | E ω ≤ q} = 0 := by simpa [h] using hcont 0
    exact hα1'.ne' (le_antisymm (this ▸ hqS) bot_le)
  -- `q ≠ ∞`: `E` has no atom at `∞`, so `P (E ≤ n) > 1 - α` for some `n`
  have hqtop : q ≠ ∞ := by
    have h_union : {ω | E ω ≠ ∞} = ⋃ n : ℕ, {ω | E ω ≤ n} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ ENNReal.exists_nat_gt h |>.imp fun _ h ↦ h.le,
        fun ⟨n, h⟩ ↦ ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) h⟩
    have h1 : P {ω | E ω ≠ ∞} = 1 := by
      rw [← Set.compl_ofPred, prob_compl_eq_one_sub (measurableSet_eq_fun hE measurable_const),
        hcont, tsub_zero]
    rw [h_union, Monotone.measure_iUnion fun m n hmn ↦
      Set.ofPred_subset_ofPred.2 fun ω hω ↦ hω.trans (Nat.mono_cast hmn)] at h1
    have h2 : 1 - α < ⨆ n : ℕ, P {ω | E ω ≤ n} := by
      rw [h1]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hα0.ne'
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 h2
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (sInf_le hn.le)
  have hK : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hαq : α * (α * q)⁻¹ = q⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hα0.ne') (Or.inl hαtop), ← mul_assoc,
      ENNReal.mul_inv_cancel hα0.ne' hαtop, one_mul]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · -- the boosting factor `(α q)⁻¹` satisfies (8): first, `P (q ≤ E) ≤ α`
    have hPq : P {ω | q ≤ E ω} ≤ α := by
      calc P {ω | q ≤ E ω} ≤ P ({ω | E ω ≤ q}ᶜ ∪ {ω | E ω = q}) :=
            measure_mono fun ω hω ↦ (eq_or_lt_of_le hω).elim (fun h ↦ Or.inr h.symm)
              fun h ↦ Or.inl (not_le.2 h)
        _ ≤ P {ω | E ω ≤ q}ᶜ + P {ω | E ω = q} := measure_union_le _ _
        _ = 1 - P {ω | E ω ≤ q} := by
            rw [hcont, add_zero, prob_compl_eq_one_sub (measurableSet_le hE measurable_const)]
        _ ≤ 1 - (1 - α) := tsub_le_tsub_left hqS 1
        _ = α := ENNReal.sub_sub_cancel ENNReal.one_ne_top hα1.le
    rw [Set.mem_ofPred_eq]
    refine iSup₂_le fun j hj ↦ ?_
    obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.1 hj
    set x := (Fintype.card ι : ℝ≥0∞) / j
    have hx1 : 1 ≤ x := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
        one_mul]
      exact_mod_cast hjK
    have h_set : {ω | x ≤ α * (α * q)⁻¹ * E ω} = {ω | q * x ≤ E ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hαq, ← ENNReal.div_eq_inv_mul, mul_comm q]
      exact ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl hqtop)
    -- then [WR22, (23)] between `q` and `q * x`
    rw [h_set]
    have h := hcond (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_mul_of_one_le_right' hx1))
      (le_mul_of_one_le_right' hx1)
    simp only at h
    rw [mul_assoc] at h
    exact ((ENNReal.mul_le_mul_iff_right hq0 hqtop).1 h).trans hPq
  · -- a larger boosting factor violates (8) at `x = 1`
    rw [Set.mem_ofPred_eq] at hb
    have h1 : P {ω | 1 ≤ α * b * E ω} ≤ α := by
      refine le_trans ?_ ((le_iSup₂ (f := fun (j : ℕ) (_ : j ∈ Icc 1 (Fintype.card ι)) ↦
        (Fintype.card ι : ℝ≥0∞) / j * P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * b * E ω})
        (Fintype.card ι) (Finset.mem_Icc.2 ⟨Fintype.card_pos, le_rfl⟩)).trans hb)
      rw [ENNReal.div_self hK (ENNReal.natCast_ne_top _), one_mul]
    by_contra hlt
    rw [not_le] at hlt
    have hb0 : α * b ≠ 0 := mul_ne_zero hα0.ne' (ne_bot_of_gt hlt)
    have hs : (α * b)⁻¹ < q := by
      rw [ENNReal.inv_lt_iff_inv_lt, ← hαq]
      exact (ENNReal.mul_lt_mul_iff_right hα0.ne' hαtop).2 hlt
    have hsS : P {ω | E ω ≤ (α * b)⁻¹} < 1 - α := not_le.1 (notMem_of_lt_csInf' hs)
    have h_sub : {ω | E ω ≤ (α * b)⁻¹}ᶜ ⊆ {ω | 1 ≤ α * b * E ω} := fun ω hω ↦ by
      have hω' : (α * b)⁻¹ < E ω := not_le.1 hω
      exact (ENNReal.inv_le_iff_le_mul (fun _ ↦ hb0) fun h ↦ by simp [h] at hω'; exact
        hω'.ne').1 hω'.le
    have := (measure_mono h_sub).trans h1
    rw [prob_compl_eq_one_sub (measurableSet_le hE measurable_const)] at this
    have h2 := ((ENNReal.cancel_of_ne ENNReal.one_ne_top).tsub_lt_tsub_iff_left_of_le
      (ENNReal.cancel_of_ne (ENNReal.sub_ne_top ENNReal.one_ne_top)) tsub_le_self).2 hsS
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hα1.le] at h2
    exact (h2.trans_le this).false

end Wang2022False
