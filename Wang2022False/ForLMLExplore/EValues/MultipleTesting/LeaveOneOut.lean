/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.EBH

/-!
# The leave-one-out argument for e-BH, and BH under independence

Once e-BH rejects a hypothesis `i`, its rejection set no longer depends on the e-value `e i`:
raising `e i` to `∞` leaves it unchanged (`ProbabilityTheory.eBH_update_top_of_mem`). Hence e-BH
rejects `i` exactly when `K ≤ α * R⁰ * e i`, with `K` the number of hypotheses and `R⁰` the number
of rejections of e-BH once `e i` is set to `∞`, a function of the other e-values
(`ProbabilityTheory.mem_eBH_iff_le_mul_card_update_top`). For the BH procedure, e-BH applied to
the inverses of p-values, this is the leave-one-out argument: BH rejects `i` exactly when
`p i ≤ α * R⁰ / K`, with `R⁰` the number of rejections of BH once `p i` is set to `0`.

If the p-value of a true null `i` is independent of the other p-values, the expectation of
`𝟙{i rejected} / R` is then `∑ r, P (p i ≤ α * r / K) * P (R⁰ = r) / r`
(`ProbabilityTheory.lintegral_ite_mem_eBH_inv_eq_sum`): at most `α / K` when `p i` is a
p-variable, and exactly `α / K` when `p i` is uniform on `[0, 1]` and `α ≤ 1`. Summing over the
true nulls gives the false discovery rate of BH under independence: at most `α * K₀ / K`
[BH95, Theorem 1], and exactly `α * K₀ / K` for uniform null p-values [WR22, Theorem 1], with `K₀`
the number of true nulls. Only the independence of each null p-value from the other p-values is
needed, not the independence of all p-values.

## Main statements

* `ProbabilityTheory.eBH_eq_of_mem_of_mem`: e-BH does not depend on the e-value of a hypothesis
  that it rejects.
* `ProbabilityTheory.mem_eBH_and_card_eq_iff`: the leave-one-out lemma of e-BH.
* `ProbabilityTheory.lintegral_ite_mem_eBH_inv_eq_sum`: the leave-one-out formula of BH under
  independence.
* `ProbabilityTheory.lintegral_fdp_eBH_inv_le_of_indepFun`: [BH95, Theorem 1], the false discovery
  rate of BH is at most `α * K₀ / K` when the p-values of the `K₀` true nulls are p-variables, each
  independent of the other p-values.
* `ProbabilityTheory.lintegral_fdp_eBH_inv_eq_of_indepFun`: [WR22, Theorem 1], it is exactly
  `α * K₀ / K` when they are moreover uniform on `[0, 1]` and `α ≤ 1`.

## References

* [BH95] Y. Benjamini and Y. Hochberg, *Controlling the false discovery rate: a practical and
  powerful approach to multiple testing*, J. R. Stat. Soc. Ser. B 57 (1995).
* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]

/-! ### The leave-one-out lemma of e-BH -/

section LeaveOneOut

variable {e e' : ι → ℝ≥0∞} {α : ℝ≥0∞} {i : ι} {r : ℕ}

/-- **e-BH does not depend on the e-value of a rejected hypothesis**: if `e` and `e'` agree off
`i` and e-BH rejects `i` for both, then it rejects the same hypotheses for both. -/
lemma eBH_eq_of_mem_of_mem (he : ∀ j ≠ i, e j = e' j) (hi : i ∈ eBH e α)
    (hi' : i ∈ eBH e' α) : eBH e α = eBH e' α := by
  wlog h : e i ≤ e' i generalizing e e'
  · exact (this (fun j hj ↦ (he j hj).symm) hi' hi (le_of_not_ge h)).symm
  have hle : e ≤ e' := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · exact h
    · exact (he j hj).le
  have hsub : eBH e α ⊆ eBH e' α := eBH_mono le_rfl hle
  refine subset_antisymm hsub (IsSelfConsistent.subset_eBH (isSelfConsistent_iff.2 fun j hj ↦ ?_))
  rcases eq_or_ne j i with rfl | hj'
  · calc (Fintype.card ι : ℝ≥0∞) ≤ α * #(eBH e α) * e j := mem_eBH_iff_le_mul_card.1 hi
      _ ≤ α * #(eBH e' α) * e j := by gcongr
  · rw [he j hj']
    exact isSelfConsistent_iff.1 isSelfConsistent_eBH j hj

/-- For a level `α ≠ 0`, e-BH rejects every hypothesis whose e-value is `∞`. -/
lemma mem_eBH_of_eq_top (hα : α ≠ 0) (hi : e i = ∞) : i ∈ eBH e α :=
  mem_eBH_iff_exists.2 ⟨{i}, isSelfConsistent_iff.2 fun j hj ↦ by
    rw [mem_singleton.1 hj, hi, card_singleton, Nat.cast_one, mul_one, ENNReal.mul_top hα]
    exact le_top, mem_singleton_self i⟩

variable [DecidableEq ι]

/-- For a level `α ≠ 0`, e-BH rejects `i` once its e-value is set to `∞`. -/
lemma mem_eBH_update_top (hα : α ≠ 0) (e : ι → ℝ≥0∞) (i : ι) :
    i ∈ eBH (Function.update e i ∞) α :=
  mem_eBH_of_eq_top hα (Function.update_self ..)

/-- For a level `α ≠ 0`, e-BH makes at least one rejection once the e-value of `i` is set to
`∞`. -/
lemma one_le_card_eBH_update_top (hα : α ≠ 0) (e : ι → ℝ≥0∞) (i : ι) :
    1 ≤ #(eBH (Function.update e i ∞) α) :=
  card_pos.2 ⟨i, mem_eBH_update_top hα e i⟩

/-- **e-BH after a rejection**: if e-BH rejects `i`, setting the e-value of `i` to `∞` does not
change its rejection set. -/
lemma eBH_update_top_of_mem (hα : α ≠ 0) (hi : i ∈ eBH e α) :
    eBH (Function.update e i ∞) α = eBH e α :=
  eBH_eq_of_mem_of_mem (fun _ hj ↦ Function.update_of_ne hj _ _) (mem_eBH_update_top hα e i) hi

/-- **The leave-one-out form of e-BH**: for a level `α ≠ 0`, e-BH rejects `i` exactly when
`K ≤ α * R⁰ * e i`, with `R⁰` the number of rejections of e-BH once the e-value of `i` is set
to `∞`. -/
lemma mem_eBH_iff_le_mul_card_update_top (hα : α ≠ 0) :
    i ∈ eBH e α ↔ (Fintype.card ι : ℝ≥0∞) ≤ α * #(eBH (Function.update e i ∞) α) * e i := by
  refine ⟨fun hi ↦ ?_, fun h ↦ ?_⟩
  · rw [eBH_update_top_of_mem hα hi]
    exact mem_eBH_iff_le_mul_card.1 hi
  -- The rejection set for the raised e-value is self-consistent for `e`.
  refine IsSelfConsistent.subset_eBH (isSelfConsistent_iff.2 fun j hj ↦ ?_)
    (mem_eBH_update_top hα e i)
  rcases eq_or_ne j i with rfl | hj'
  · exact h
  · have := isSelfConsistent_iff.1 isSelfConsistent_eBH j hj
    rwa [Function.update_of_ne hj'] at this

/-- **The leave-one-out lemma of e-BH**: for a level `α ≠ 0`, e-BH rejects `i`
and `r` hypotheses in all exactly when `K ≤ α * r * e i` and e-BH rejects `r` hypotheses once the
e-value of `i` is set to `∞`. For the BH procedure, e-BH applied to the inverses of p-values, the
latter is BH applied to the p-values with `p i` set to `0`. -/
lemma mem_eBH_and_card_eq_iff (hα : α ≠ 0) :
    i ∈ eBH e α ∧ #(eBH e α) = r ↔
      (Fintype.card ι : ℝ≥0∞) ≤ α * r * e i ∧ #(eBH (Function.update e i ∞) α) = r := by
  constructor
  · rintro ⟨hi, rfl⟩
    exact ⟨mem_eBH_iff_le_mul_card.1 hi, by rw [eBH_update_top_of_mem hα hi]⟩
  · rintro ⟨h, rfl⟩
    have hi := (mem_eBH_iff_le_mul_card_update_top hα).2 h
    exact ⟨hi, by rw [eBH_update_top_of_mem hα hi]⟩

end LeaveOneOut

/-! ### BH under independence -/

section Independence

variable [DecidableEq ι] {P : Measure Ω} {p : ι → Ω → ℝ≥0∞} {α : ℝ≥0∞} {i : ι} {N : Finset ι}

/-- For `c ∉ {0, ∞}`, `c ≤ a * x⁻¹` implies `x ≤ a / c`. -/
private lemma le_div_of_le_mul_inv {a c x : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞)
    (h : c ≤ a * x⁻¹) : x ≤ a / c := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · exact absurd (nonpos_iff_eq_zero.1 (by simpa using h)) hc₀
  rcases eq_or_ne a ∞ with rfl | ha
  · simp [ENNReal.top_div_of_ne_top hc]
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inr ha₀) (.inr ha)] at h
  rwa [ENNReal.le_div_iff_mul_le (.inl hc₀) (.inl hc), mul_comm]

/-- For `a, c ∉ {0, ∞}`, `c ≤ a * x⁻¹` exactly when `x ≤ a / c`. -/
private lemma le_mul_inv_iff_le_div {a c x : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) (ha₀ : a ≠ 0)
    (ha : a ≠ ∞) : c ≤ a * x⁻¹ ↔ x ≤ a / c := by
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inr ha₀) (.inr ha),
    ENNReal.le_div_iff_mul_le (.inl hc₀) (.inl hc), mul_comm]

/-- The indicator that BH rejects `i`, divided by the number of rejections, is measurable. -/
private lemma measurable_ite_mem_eBH_inv (hp : ∀ j, Measurable (p j)) (α : ℝ≥0∞) (i : ι) :
    Measurable fun ω ↦ if i ∈ eBH (fun j ↦ (p j ω)⁻¹) α then
      (#(eBH (fun j ↦ (p j ω)⁻¹) α) : ℝ≥0∞)⁻¹ else 0 :=
  (measurable_of_finite fun R : Finset ι ↦ if i ∈ R then (#R : ℝ≥0∞)⁻¹ else 0).comp
    (measurable_eBH (fun j ↦ (hp j).inv) α)

/-- **The leave-one-out formula of BH under independence**: if the p-value of `i` is independent
of the other p-values, the expectation of `𝟙{i ∈ R} / #R`, for the rejection set `R` of BH at a
level `α ≠ 0`, is `∑ r ∈ [1, K], P (K ≤ α * r / p i) * P (R⁰ = r) / r`, with `R⁰` the number of
rejections of BH once `p i` is set to `0`, a function of the other p-values. -/
lemma lintegral_ite_mem_eBH_inv_eq_sum (hp : ∀ j, Measurable (p j))
    (hindep : IndepFun (p i) (fun ω (j : {j // j ≠ i}) ↦ p j ω) P) (hα : α ≠ 0) :
    ∫⁻ ω, (if i ∈ eBH (fun j ↦ (p j ω)⁻¹) α then
      (#(eBH (fun j ↦ (p j ω)⁻¹) α) : ℝ≥0∞)⁻¹ else 0) ∂P =
      ∑ r ∈ Icc 1 (Fintype.card ι), (r : ℝ≥0∞)⁻¹ *
        (P {ω | (Fintype.card ι : ℝ≥0∞) ≤ α * r * (p i ω)⁻¹} *
          P {ω | #(eBH (Function.update (fun j ↦ (p j ω)⁻¹) i ∞) α) = r}) := by
  set K := Fintype.card ι
  -- The number of rejections once `p i` is set to `0`, as a function of the other p-values.
  set G : ({j // j ≠ i} → ℝ≥0∞) → ℕ :=
    fun x ↦ #(eBH (fun j ↦ if h : j = i then ∞ else (x ⟨j, h⟩)⁻¹) α) with hG
  have hGX (ω : Ω) : G (fun j : {j // j ≠ i} ↦ p j ω) =
      #(eBH (Function.update (fun j ↦ (p j ω)⁻¹) i ∞) α) := by
    simp only [hG]
    congr 2
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  have hGm : Measurable G := by
    have hE (j : ι) : Measurable fun x : {j // j ≠ i} → ℝ≥0∞ ↦
        if h : j = i then ∞ else (x ⟨j, h⟩)⁻¹ := by
      by_cases h : j = i
      · simp only [h, dite_true]
        exact measurable_const
      · simp only [h, dite_false]
        exact (measurable_pi_apply _).inv
    exact (measurable_of_finite fun R : Finset ι ↦ #R).comp (measurable_eBH hE α)
  have hXm : Measurable fun ω (j : {j // j ≠ i}) ↦ p j ω := measurable_pi_iff.2 fun j ↦ hp j
  have hA (r : ℕ) : MeasurableSet {x : ℝ≥0∞ | (K : ℝ≥0∞) ≤ α * r * x⁻¹} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_inv)
  have hB (r : ℕ) : {ω | #(eBH (Function.update (fun j ↦ (p j ω)⁻¹) i ∞) α) = r} =
      (fun ω (j : {j // j ≠ i}) ↦ p j ω) ⁻¹' (G ⁻¹' {r}) := by
    ext ω
    simp [hGX]
  have hAB (r : ℕ) : MeasurableSet ({ω | (K : ℝ≥0∞) ≤ α * r * (p i ω)⁻¹} ∩
      {ω | #(eBH (Function.update (fun j ↦ (p j ω)⁻¹) i ∞) α) = r}) := by
    refine ((hp i) (hA r)).inter ?_
    rw [hB r]
    exact hXm (hGm (measurableSet_singleton r))
  -- Pointwise, `𝟙{i ∈ R} / #R` is the sum over `r` of `𝟙{K ≤ α * r / p i, R⁰ = r} / r`.
  have hpt (ω : Ω) : (if i ∈ eBH (fun j ↦ (p j ω)⁻¹) α then
      (#(eBH (fun j ↦ (p j ω)⁻¹) α) : ℝ≥0∞)⁻¹ else 0) =
      ∑ r ∈ Icc 1 K, (r : ℝ≥0∞)⁻¹ * ({ω | (K : ℝ≥0∞) ≤ α * r * (p i ω)⁻¹} ∩
        {ω | #(eBH (Function.update (fun j ↦ (p j ω)⁻¹) i ∞) α) = r}).indicator 1 ω := by
    have hmem : #(eBH (Function.update (fun j ↦ (p j ω)⁻¹) i ∞) α) ∈ Icc 1 K :=
      mem_Icc.2 ⟨one_le_card_eBH_update_top hα _ i, card_le_univ _⟩
    rw [sum_eq_single_of_mem _ hmem fun r _ hr ↦ by
      simp [Set.indicator, Ne.symm hr]]
    simp only [Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, and_true, Pi.one_apply,
      mul_ite, mul_one, mul_zero]
    by_cases hi : i ∈ eBH (fun j ↦ (p j ω)⁻¹) α
    · rw [ite_eq_left hi, ite_eq_left ((mem_eBH_iff_le_mul_card_update_top hα).1 hi),
        eBH_update_top_of_mem hα hi]
    · rw [ite_eq_right hi, ite_eq_right fun h ↦ hi ((mem_eBH_iff_le_mul_card_update_top hα).2 h)]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun r _ ↦ (measurable_one.indicator (hAB r)).const_mul _]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (hAB r)), lintegral_indicator_one (hAB r),
    hB r]
  exact congrArg _
    (hindep.measure_inter_preimage_eq_mul _ _ (hA r) (hGm (measurableSet_singleton r)))

/-- Cancelling `r ∉ {0, ∞}` in `r⁻¹ * (a * r / c * x)`. -/
private lemma inv_mul_mul_div_mul {r a c x : ℝ≥0∞} (hr₀ : r ≠ 0) (hr : r ≠ ∞) :
    r⁻¹ * (a * r / c * x) = a / c * x := by
  simp only [div_eq_mul_inv]
  calc r⁻¹ * (a * r * c⁻¹ * x) = a * c⁻¹ * x * (r⁻¹ * r) := by ring
    _ = a * c⁻¹ * x := by rw [ENNReal.inv_mul_cancel hr₀ hr, mul_one]

/-- The events `R⁰ = r`, for `r ∈ [1, K]`, partition the sample space. -/
private lemma sum_measure_card_eBH_update_top_eq (hp : ∀ j, Measurable (p j)) (hα : α ≠ 0)
    (i : ι) :
    ∑ r ∈ Icc 1 (Fintype.card ι),
      P {ω | #(eBH (Function.update (fun j ↦ (p j ω)⁻¹) i ∞) α) = r} = P Set.univ := by
  set R₀ : Ω → ℕ := fun ω ↦ #(eBH (Function.update (fun j ↦ (p j ω)⁻¹) i ∞) α)
  have hR₀ : Measurable R₀ := by
    refine (measurable_of_finite fun R : Finset ι ↦ #R).comp (measurable_eBH (fun j ↦ ?_) α)
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]
      exact measurable_const
    · simp only [Function.update_of_ne h]
      exact (hp j).inv
  have := sum_measure_preimage_singleton (μ := P) (Icc 1 (Fintype.card ι))
    (fun r _ ↦ hR₀ (measurableSet_singleton r))
  refine this.trans (congrArg P (Set.eq_univ_of_forall fun ω ↦ ?_))
  exact mem_coe.2 (mem_Icc.2 ⟨one_le_card_eBH_update_top hα _ i, card_le_univ _⟩)

/-- **BH under independence, for one true null**: if the p-value of `i` is a
p-variable independent of the other p-values, then `𝔼[𝟙{i ∈ R} / #R] ≤ α / K` for the rejection
set `R` of BH at level `α`. -/
lemma lintegral_ite_mem_eBH_inv_le [IsZeroOrProbabilityMeasure P] (hp : ∀ j, Measurable (p j))
    (hindep : IndepFun (p i) (fun ω (j : {j // j ≠ i}) ↦ p j ω) P) (hpi : IsPVar (p i) {P})
    (α : ℝ≥0∞) :
    ∫⁻ ω, (if i ∈ eBH (fun j ↦ (p j ω)⁻¹) α then
      (#(eBH (fun j ↦ (p j ω)⁻¹) α) : ℝ≥0∞)⁻¹ else 0) ∂P ≤ α / Fintype.card ι := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  have hK₀ : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
    have : Nonempty ι := ⟨i⟩
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [lintegral_ite_mem_eBH_inv_eq_sum hp hindep hα]
  calc ∑ r ∈ Icc 1 (Fintype.card ι), (r : ℝ≥0∞)⁻¹ *
        (P {ω | (Fintype.card ι : ℝ≥0∞) ≤ α * r * (p i ω)⁻¹} *
          P {ω | #(eBH (Function.update (fun j ↦ (p j ω)⁻¹) i ∞) α) = r})
      ≤ ∑ r ∈ Icc 1 (Fintype.card ι), (r : ℝ≥0∞)⁻¹ * (α * r / Fintype.card ι *
          P {ω | #(eBH (Function.update (fun j ↦ (p j ω)⁻¹) i ∞) α) = r}) := by
        gcongr with r
        exact (measure_mono fun ω hω ↦ le_div_of_le_mul_inv hK₀ (ENNReal.natCast_ne_top _)
          hω).trans (hpi.measure_le_le P rfl _)
    _ = α / Fintype.card ι * ∑ r ∈ Icc 1 (Fintype.card ι),
          P {ω | #(eBH (Function.update (fun j ↦ (p j ω)⁻¹) i ∞) α) = r} := by
        rw [mul_sum]
        refine sum_congr rfl fun r hr ↦ ?_
        have hr₀ : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by have := (mem_Icc.1 hr).1; omega)
        exact inv_mul_mul_div_mul hr₀ (ENNReal.natCast_ne_top r)
    _ ≤ α / Fintype.card ι := by
        rw [sum_measure_card_eBH_update_top_eq hp hα i]
        exact mul_le_of_le_one_right' prob_le_one

/-- **BH under independence, for one uniform true null**: if the p-value of `i` is uniform on
`[0, 1]` and independent of the other p-values, then `𝔼[𝟙{i ∈ R} / #R] = α / K` for the rejection
set `R` of BH at level `α ≤ 1`. The uniformity makes `P` a probability measure. -/
lemma lintegral_ite_mem_eBH_inv_eq (hp : ∀ j, Measurable (p j))
    (hindep : IndepFun (p i) (fun ω (j : {j // j ≠ i}) ↦ p j ω) P)
    (hunif : ∀ t, P {ω | p i ω ≤ t} = min t 1) (hα₁ : α ≤ 1) :
    ∫⁻ ω, (if i ∈ eBH (fun j ↦ (p j ω)⁻¹) α then
      (#(eBH (fun j ↦ (p j ω)⁻¹) α) : ℝ≥0∞)⁻¹ else 0) ∂P = α / Fintype.card ι := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  have hα' : α ≠ ∞ := (hα₁.trans_lt ENNReal.one_lt_top).ne
  have hK₀ : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
    have : Nonempty ι := ⟨i⟩
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hP : P Set.univ = 1 := by simpa using hunif ∞
  rw [lintegral_ite_mem_eBH_inv_eq_sum hp hindep hα, ← mul_one (α / _), ← hP,
    ← sum_measure_card_eBH_update_top_eq hp hα i, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr₀ : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by have := (mem_Icc.1 hr).1; omega)
  have hαr₀ : α * r ≠ 0 := mul_ne_zero hα hr₀
  have hαr : α * r ≠ ∞ := ENNReal.mul_ne_top hα' (ENNReal.natCast_ne_top r)
  have hset : {ω | (Fintype.card ι : ℝ≥0∞) ≤ α * r * (p i ω)⁻¹} =
      {ω | p i ω ≤ α * r / Fintype.card ι} := by
    ext ω
    exact le_mul_inv_iff_le_div hK₀ (ENNReal.natCast_ne_top _) hαr₀ hαr
  have hle : α * r / Fintype.card ι ≤ 1 := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact (mul_le_of_le_one_left' hα₁).trans (Nat.cast_le.2 (mem_Icc.1 hr).2)
  rw [hset, hunif, min_eq_left hle]
  exact inv_mul_mul_div_mul hr₀ (ENNReal.natCast_ne_top r)

/-- **The false discovery rate of BH under independence** [BH95, Theorem 1]: if the p-values of
the true nulls `N` are p-variables, each independent of the other p-values, then BH at level `α`,
e-BH applied to `p⁻¹`, has false discovery rate at most `α * #N / K`, with `K` the number of
hypotheses. -/
theorem lintegral_fdp_eBH_inv_le_of_indepFun [IsZeroOrProbabilityMeasure P]
    (hp : ∀ j, Measurable (p j))
    (hindep : ∀ i ∈ N, IndepFun (p i) (fun ω (j : {j // j ≠ i}) ↦ p j ω) P)
    (hpN : ∀ i ∈ N, IsPVar (p i) {P}) (α : ℝ≥0∞) :
    ∫⁻ ω, fdp N (eBH (fun j ↦ (p j ω)⁻¹) α) ∂P ≤ α * #N / Fintype.card ι := by
  simp_rw [fdp_eq_sum_inv_card, inter_comm _ N, ← sum_ite_mem]
  rw [lintegral_finsetSum _ fun i _ ↦ measurable_ite_mem_eBH_inv hp α i, mul_comm,
    mul_div_assoc, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi ↦ lintegral_ite_mem_eBH_inv_le hp (hindep i hi) (hpN i hi) α

/-- **The false discovery rate of BH under independence, for uniform true nulls** [WR22, Theorem 1],
in the corrected form of the equality: if the p-values of the true nulls `N` are uniform on
`[0, 1]`, each independent of the other p-values, then BH at level `α ≤ 1` has false discovery
rate exactly `α * #N / K`, with `K` the number of hypotheses. [WR22, Theorem 1] asks instead for
i.i.d. uniform null p-values under PRDS, which does not suffice. -/
theorem lintegral_fdp_eBH_inv_eq_of_indepFun (hp : ∀ j, Measurable (p j))
    (hindep : ∀ i ∈ N, IndepFun (p i) (fun ω (j : {j // j ≠ i}) ↦ p j ω) P)
    (hunif : ∀ i ∈ N, ∀ t, P {ω | p i ω ≤ t} = min t 1) (hα : α ≤ 1) :
    ∫⁻ ω, fdp N (eBH (fun j ↦ (p j ω)⁻¹) α) ∂P = α * #N / Fintype.card ι := by
  simp_rw [fdp_eq_sum_inv_card, inter_comm _ N, ← sum_ite_mem]
  rw [lintegral_finsetSum _ fun i _ ↦ measurable_ite_mem_eBH_inv hp α i, mul_comm,
    mul_div_assoc, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi ↦ lintegral_ite_mem_eBH_inv_eq hp (hindep i hi) (hunif i hi) hα

end Independence

end ProbabilityTheory
