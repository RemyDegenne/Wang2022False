/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.EBH

/-!
# The threshold of e-BH

For `K` hypotheses and a level `α ∉ {0, ∞}`, the e-BH procedure rejects exactly the hypotheses
whose e-values are at least its threshold `K / (α * max k* 1)`, with `k*` its number of rejections
[WR22, Proposition 1]. This threshold is the least `t` such that `K / α ≤ t * R t`, with
`R t = max #{k | t ≤ e k} 1` the number of e-values at least `t`, or `1` if there is none, and
it satisfies `t * R t = K / α`: it is the threshold `t_α` of [WR22, (6)]. Hence the false
discovery proportion of e-BH for the true nulls `N` is `α / K * ∑ k ∈ N, t_α * 𝟙{t_α ≤ e k}`
[WR22, (35)].

## Main statements

* `ProbabilityTheory.mem_eBH_iff_div_le`, `ProbabilityTheory.eBH_eq_filter_div_le`: e-BH rejects
  exactly the hypotheses whose e-values are at least `K / (α * max k* 1)` [WR22, Proposition 1].
* `ProbabilityTheory.isLeast_div_mul_max_card_eBH`,
  `ProbabilityTheory.div_mul_max_card_eBH_mul_max_card`: `K / (α * max k* 1)` is the least `t`
  with `K / α ≤ t * R t`, and `t * R t = K / α` there [WR22, Proposition 1].
* `ProbabilityTheory.fdp_eBH_eq`, `ProbabilityTheory.lintegral_fdp_eBH_eq`: the false discovery
  proportion and the false discovery rate of e-BH through its threshold [WR22, Theorem 3].

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {e : ι → ℝ≥0∞} {α t : ℝ≥0∞} {i : ι}

/-- The e-values at least `t` form a self-consistent set at level `α` as soon as
`K ≤ α * #{k | t ≤ e k} * t`. -/
lemma isSelfConsistent_filter_le (h : (Fintype.card ι : ℝ≥0∞) ≤ α * #{k | t ≤ e k} * t) :
    IsSelfConsistent e α {k | t ≤ e k} := isSelfConsistent_iff.2 fun _ hk ↦
  h.trans (mul_le_mul_right (mem_filter.1 hk).2 _)

omit [Fintype ι] in
/-- `1 ≤ max #R 1`, as an extended nonnegative real. -/
private lemma one_le_max_card (R : Finset ι) : (1 : ℝ≥0∞) ≤ max (#R : ℝ≥0∞) 1 :=
  le_max_right _ _

omit [Fintype ι] in
private lemma max_card_ne_top (R : Finset ι) : max (#R : ℝ≥0∞) 1 ≠ ∞ :=
  max_ne_top (ENNReal.natCast_ne_top _) ENNReal.one_ne_top

omit [Fintype ι] in
private lemma max_card_ne_zero (R : Finset ι) : max (#R : ℝ≥0∞) 1 ≠ 0 :=
  (zero_lt_one.trans_le (one_le_max_card R)).ne'

/-- **The threshold form of e-BH** [WR22, Proposition 1]: for a level `α ∉ {0, ∞}`, e-BH rejects
`i` exactly when `e i` is at least `K / (α * max k* 1)`, with `k*` the number of rejections. -/
lemma mem_eBH_iff_div_le (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    i ∈ eBH e α ↔ (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH e α) : ℝ≥0∞) 1) ≤ e i := by
  have hne : α * max (#(eBH e α) : ℝ≥0∞) 1 ≠ 0 := mul_ne_zero hα₀ (max_card_ne_zero _)
  have hnt : α * max (#(eBH e α) : ℝ≥0∞) 1 ≠ ∞ := ENNReal.mul_ne_top hα (max_card_ne_top _)
  rw [ENNReal.div_le_iff hne hnt, mul_comm (e i)]
  rcases (eBH e α).eq_empty_or_nonempty with h | h
  · refine ⟨fun hi ↦ by simp [h] at hi, fun hle ↦ ?_⟩
    have hsc : IsSelfConsistent e α {i} := isSelfConsistent_iff.2 fun j hj ↦ by
      rw [mem_singleton.1 hj, card_singleton, Nat.cast_one]
      simpa [h] using hle
    simpa [h] using hsc.subset_eBH (mem_singleton_self i)
  · rw [max_eq_left (Nat.one_le_cast.2 h.card_pos)]
    exact mem_eBH_iff_le_mul_card

/-- **e-BH rejects the e-values above its threshold** [WR22, Proposition 1]: for a level
`α ∉ {0, ∞}`, e-BH rejects the hypotheses whose e-values are at least `K / (α * max k* 1)`. -/
lemma eBH_eq_filter_div_le (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    eBH e α =
      ({k | (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH e α) : ℝ≥0∞) 1) ≤ e k} : Finset ι) := by
  ext k
  rw [mem_filter, mem_eBH_iff_div_le hα₀ hα, and_iff_right (mem_univ k)]

/-- **The threshold of e-BH** [WR22, Proposition 1]: for a level `α ∉ {0, ∞}`, the threshold
`t = K / (α * max k* 1)` of e-BH satisfies `t * R t = K / α`, with `R t = max #{k | t ≤ e k} 1`.
-/
lemma div_mul_max_card_eBH_mul_max_card (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH e α) : ℝ≥0∞) 1) *
        max (#{k | (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH e α) : ℝ≥0∞) 1) ≤ e k} : ℝ≥0∞) 1 =
      Fintype.card ι / α := by
  rw [← eBH_eq_filter_div_le hα₀ hα, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hα₀) (Or.inl hα),
    mul_assoc, mul_assoc, ENNReal.inv_mul_cancel (max_card_ne_zero _) (max_card_ne_top _),
    mul_one, div_eq_mul_inv]

/-- **The threshold of e-BH is the least admissible one** [WR22, Proposition 1]: for a level
`α ∉ {0, ∞}`, `K / (α * max k* 1)` is the least `t` such that `K / α ≤ t * R t`, with
`R t = max #{k | t ≤ e k} 1` the number of e-values at least `t`, or `1` if there is none. -/
lemma isLeast_div_mul_max_card_eBH (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    IsLeast {t | (Fintype.card ι : ℝ≥0∞) / α ≤ t * max (#{k | t ≤ e k} : ℝ≥0∞) 1}
      ((Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH e α) : ℝ≥0∞) 1)) := by
  refine ⟨(div_mul_max_card_eBH_mul_max_card hα₀ hα).ge, fun t ht ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at ht
  rcases Nat.eq_zero_or_pos #{k | t ≤ e k} with h0 | hpos
  · -- No e-value is at least `t`, so `t ≥ K / α`, which is at least the threshold.
    rw [h0, Nat.cast_zero, max_eq_right zero_le_one, mul_one] at ht
    refine le_trans ?_ ht
    gcongr
    exact le_mul_of_one_le_right' (one_le_max_card _)
  · -- The e-values at least `t` form a self-consistent set, so there are at most `k*` of them.
    have hle : (Fintype.card ι : ℝ≥0∞) ≤ α * #{k | t ≤ e k} * t := by
      rw [max_eq_left (Nat.one_le_cast.2 hpos), ENNReal.div_le_iff hα₀ hα] at ht
      calc (Fintype.card ι : ℝ≥0∞) ≤ t * #{k | t ≤ e k} * α := ht
        _ = α * #{k | t ≤ e k} * t := by ring
    have hcard : #{k | t ≤ e k} ≤ #(eBH e α) :=
      card_le_card (isSelfConsistent_filter_le hle).subset_eBH
    have hcard' : (#{k | t ≤ e k} : ℝ≥0∞) ≤ max (#(eBH e α) : ℝ≥0∞) 1 :=
      le_max_of_le_left (Nat.cast_le.2 hcard)
    rw [ENNReal.div_le_iff (mul_ne_zero hα₀ (max_card_ne_zero _))
      (ENNReal.mul_ne_top hα (max_card_ne_top _))]
    calc (Fintype.card ι : ℝ≥0∞) ≤ α * #{k | t ≤ e k} * t := hle
      _ ≤ α * max (#(eBH e α) : ℝ≥0∞) 1 * t := by gcongr
      _ = t * (α * max (#(eBH e α) : ℝ≥0∞) 1) := mul_comm _ _

/-- **The false discovery proportion of e-BH** [WR22, (35)]: for a level `α ∉ {0, ∞}` and the
threshold `t = K / (α * max k* 1)` of e-BH, the false discovery proportion of e-BH for the true
nulls `N` is `α / K * ∑ k ∈ N, t * 𝟙{t ≤ e k}`. -/
lemma fdp_eBH_eq [DecidableEq ι] (hα₀ : α ≠ 0) (hα : α ≠ ∞) (N : Finset ι) :
    fdp N (eBH e α) = α / Fintype.card ι * ∑ k ∈ N,
      if (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH e α) : ℝ≥0∞) 1) ≤ e k then
        (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH e α) : ℝ≥0∞) 1) else 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim N ∅]
  have hK : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hmem (k : ι) := mem_eBH_iff_div_le (e := e) (i := k) hα₀ hα
  have ht : α / Fintype.card ι * ((Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH e α) : ℝ≥0∞) 1)) =
      (max (#(eBH e α) : ℝ≥0∞) 1)⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hα₀) (Or.inl hα)]
    calc α * (Fintype.card ι : ℝ≥0∞)⁻¹ * (Fintype.card ι * (α⁻¹ * (max (#(eBH e α) : ℝ≥0∞) 1)⁻¹))
        = (α * α⁻¹) * ((Fintype.card ι : ℝ≥0∞)⁻¹ * Fintype.card ι) *
            (max (#(eBH e α) : ℝ≥0∞) 1)⁻¹ := by ring
      _ = (max (#(eBH e α) : ℝ≥0∞) 1)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hα₀ hα, ENNReal.inv_mul_cancel hK (ENNReal.natCast_ne_top _),
          one_mul, one_mul]
  generalize (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH e α) : ℝ≥0∞) 1) = t at hmem ht ⊢
  have hR : eBH e α ∩ N = {k ∈ N | t ≤ e k} := by
    ext k
    rw [mem_inter, mem_filter, hmem, and_comm]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, fdp_def, hR, div_eq_mul_inv,
    ← ht]
  ring

/-- **The false discovery rate of e-BH through its threshold** [WR22, Theorem 3]: for
measurable statistics `E k` with any dependence and a level `α ∉ {0, ∞}`, with
`t = K / (α * max k* 1)` the threshold of e-BH applied to `E · ω`, the false discovery rate of e-BH
for the true nulls `N` is `α / K * ∑ k ∈ N, 𝔼[t * 𝟙{t ≤ E k}]`. -/
lemma lintegral_fdp_eBH_eq [DecidableEq ι] {P : Measure Ω} {E : ι → Ω → ℝ≥0∞}
    (hE : ∀ k, Measurable (E k)) (hα₀ : α ≠ 0) (hα : α ≠ ∞) (N : Finset ι) :
    ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P = α / Fintype.card ι * ∑ k ∈ N, ∫⁻ ω,
      (if (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH (E · ω) α) : ℝ≥0∞) 1) ≤ E k ω then
        (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH (E · ω) α) : ℝ≥0∞) 1) else 0) ∂P := by
  have ht : Measurable fun ω ↦
      (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH (E · ω) α) : ℝ≥0∞) 1) :=
    measurable_const.div (measurable_const.mul
      (((measurable_card_eBH α).comp (Measurable.of_eval hE)).max measurable_const))
  have hterm (k : ι) : Measurable fun ω ↦
      if (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH (E · ω) α) : ℝ≥0∞) 1) ≤ E k ω then
        (Fintype.card ι : ℝ≥0∞) / (α * max (#(eBH (E · ω) α) : ℝ≥0∞) 1) else 0 :=
    Measurable.ite (measurableSet_le ht (hE k)) ht measurable_const
  simp_rw [fdp_eBH_eq hα₀ hα]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦ hterm k),
    lintegral_finsetSum _ fun k _ ↦ hterm k]

end ProbabilityTheory
