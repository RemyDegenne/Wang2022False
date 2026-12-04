/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.WR2022.Defs
public import Wang2022False.ForLMLExplore.EValues.Calibrator

/-!
# Boosting calibrated e-values under PRDS

[WR22, Example 5]: for the calibrated e-values `E = κ * U ^ (κ - 1)` of [WR22, Example 2],
`t * P (E ≥ t) = (κ * t ^ (- κ)) ^ (1 / (1 - κ))` for `t ≥ κ`, a nonincreasing function, so that
[WR22, (23)] holds; for `b ≥ 1`, `z(b) = max_{x ∈ K / 𝒦} x * P (α * b * E ≥ x)` [WR22, (22)] is
`P (α * b * E ≥ 1) = (κ * α * b) ^ (1 / (1 - κ))`; and, by Proposition 3 of [WR22], the best
boosting factor is `(κ * α ^ κ)⁻¹`. The formula for `z(b)` needs `α * b * κ ≤ 1`, which the paper
omits (erratum E2); the best boosting factor satisfies it.

The proof starts from the tail `P (t ≤ E) = (κ / t) ^ (1 / (1 - κ))` for `t ≥ κ`
(`ProbabilityTheory.measure_le_powCalibrator`), and proves the last claim directly rather than
through Proposition 3 of [WR22]: by the monotonicity of `x * P (α * b * E ≥ x)` in `x`, the
condition [WR22, (8)] reads `(κ * α * b) ^ (1 / (1 - κ)) ≤ α` as long as `α * b * κ ≤ 1`.

## Main statements

* `Wang2022False.example_5`: the tail of `E`, the formula for `z(b)` and the best boosting
  factor.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Wang2022False

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **[WR22, Example 5]**: for `κ ∈ (0, 1)`, a uniform `U` on `[0, 1]`, `E = κ * U ^ (κ - 1)` and
`α ∈ (0, 1)`:
* `t * P (E ≥ t) = (κ * t ^ (- κ)) ^ (1 / (1 - κ))` for `t ≥ κ`, and this is nonincreasing in
  `t ≥ κ`;
* for `b ≥ 1` with `α * b * κ ≤ 1` (erratum E2),
  `max_{x ∈ K / 𝒦} x * P (α * b * E ≥ x) = P (α * b * E ≥ 1) = (κ * α * b) ^ (1 / (1 - κ))`;
* `(κ * α ^ κ)⁻¹` is the largest `b` with `max_{x ∈ K / 𝒦} x * P (α * b * E ≥ x) ≤ α`.

The proof uses neither the measurability of `U` nor that `P` is a probability measure, which
follows from the law of `U`. -/
@[nolint unusedArguments]
theorem example_5 [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι] {U : Ω → ℝ≥0∞}
    (_hU : Measurable U) (hUunif : ∀ t, P {ω | U ω ≤ t} = min t 1) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ1 : κ < 1) {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ t, ENNReal.ofReal κ ≤ t →
      t * P {ω | t ≤ powCalibrator κ (U ω)} = (ENNReal.ofReal κ * t ^ (-κ)) ^ (1 - κ)⁻¹) ∧
    AntitoneOn (fun t ↦ t * P {ω | t ≤ powCalibrator κ (U ω)}) (Set.Ici (ENNReal.ofReal κ)) ∧
    (∀ b, 1 ≤ b → α * b * ENNReal.ofReal κ ≤ 1 →
      (⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
          P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * b * powCalibrator κ (U ω)}) =
        P {ω | 1 ≤ α * b * powCalibrator κ (U ω)} ∧
      P {ω | 1 ≤ α * b * powCalibrator κ (U ω)} = (ENNReal.ofReal κ * α * b) ^ (1 - κ)⁻¹) ∧
    IsGreatest {b | (⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
        P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * b * powCalibrator κ (U ω)}) ≤ α}
      (ENNReal.ofReal κ * α ^ κ)⁻¹ := by
  set k := ENNReal.ofReal κ with hk_def
  set E := fun ω ↦ powCalibrator κ (U ω) with hE_def
  have hr : 0 < 1 - κ := sub_pos.2 hκ1
  have hr' : 0 ≤ (1 - κ)⁻¹ := inv_nonneg.2 hr.le
  have hk0 : k ≠ 0 := (ENNReal.ofReal_pos.2 hκ0).ne'
  have hktop : k ≠ ∞ := ENNReal.ofReal_ne_top
  have hαtop : α ≠ ∞ := hα1.ne_top
  have htail (t : ℝ≥0∞) (ht : k ≤ t) : P {ω | t ≤ E ω} = (k / t) ^ (1 - κ)⁻¹ :=
    measure_le_powCalibrator hUunif hκ0 hκ1 ht
  -- (i) the formula for `t * P (t ≤ E)`
  have h1 (t : ℝ≥0∞) (ht : k ≤ t) :
      t * P {ω | t ≤ E ω} = (k * t ^ (-κ)) ^ (1 - κ)⁻¹ := by
    rw [htail t ht]
    have ht0 : t ≠ 0 := ((ENNReal.ofReal_pos.2 hκ0).trans_le ht).ne'
    rcases eq_or_ne t ∞ with rfl | httop
    · simp [ENNReal.top_rpow_of_neg (neg_lt_zero.2 hκ0), ENNReal.zero_rpow_of_pos (inv_pos.2 hr)]
    calc t * (k / t) ^ (1 - κ)⁻¹ = k ^ (1 - κ)⁻¹ * (t ^ (1 : ℝ) / t ^ (1 - κ)⁻¹) := by
          rw [ENNReal.div_rpow_of_nonneg _ _ hr', ENNReal.rpow_one, div_eq_mul_inv,
            div_eq_mul_inv]
          ring
      _ = k ^ (1 - κ)⁻¹ * t ^ (-κ * (1 - κ)⁻¹) := by
          rw [← ENNReal.rpow_sub _ _ ht0 httop]
          congr 2
          field_simp
          ring
      _ = (k * t ^ (-κ)) ^ (1 - κ)⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr', ← ENNReal.rpow_mul]
  -- (ii) it is nonincreasing
  have h2 : AntitoneOn (fun t ↦ t * P {ω | t ≤ E ω}) (Set.Ici k) := by
    intro s hs t ht hst
    simp only
    rw [h1 s hs, h1 t ht]
    refine ENNReal.rpow_le_rpow (mul_le_mul_right ?_ _) hr'
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv' (ENNReal.rpow_le_rpow hst hκ0.le)
  -- (iii) the maximum over `x ∈ K / 𝒦` is attained at `x = 1`
  have hK : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h3 (b : ℝ≥0∞) (hb : 1 ≤ b) (hbk : α * b * k ≤ 1) :
      (⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
          P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * b * E ω}) = P {ω | 1 ≤ α * b * E ω} ∧
        P {ω | 1 ≤ α * b * E ω} = (k * α * b) ^ (1 - κ)⁻¹ := by
    set a := α * b
    have ha0 : a ≠ 0 := mul_ne_zero hα0.ne' (one_pos.trans_le hb).ne'
    have hatop : a ≠ ∞ := fun h ↦ by
      rw [h, ENNReal.top_mul hk0] at hbk
      exact absurd hbk (by simp)
    have hka : k ≤ a⁻¹ := ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm])
    have h_set (x : ℝ≥0∞) : {ω | x ≤ a * E ω} = {ω | x / a ≤ E ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hatop), mul_comm]
    have h_one : {ω | 1 ≤ a * E ω} = {ω | a⁻¹ ≤ E ω} := by rw [h_set, one_div]
    have key (x : ℝ≥0∞) (hx1 : 1 ≤ x) : x * P {ω | x ≤ a * E ω} ≤ P {ω | 1 ≤ a * E ω} := by
      have hxa : a⁻¹ ≤ x / a := by
        rw [← one_div]
        exact ENNReal.div_le_div_right hx1 a
      calc x * P {ω | x ≤ a * E ω} = a * (x / a * P {ω | x / a ≤ E ω}) := by
            rw [h_set, ← mul_assoc, ENNReal.mul_div_cancel ha0 hatop]
        _ ≤ a * (a⁻¹ * P {ω | a⁻¹ ≤ E ω}) :=
            mul_le_mul_right (h2 (Set.mem_Ici.2 hka) (Set.mem_Ici.2 (hka.trans hxa)) hxa) a
        _ = P {ω | 1 ≤ a * E ω} := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hatop, one_mul, h_one]
    refine ⟨le_antisymm (iSup₂_le fun j hj ↦ key _ ?_) ?_, ?_⟩
    · obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.1 hj
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
        one_mul]
      exact_mod_cast hjK
    · refine le_trans ?_ (le_iSup₂ (f := fun (j : ℕ) (_ : j ∈ Icc 1 (Fintype.card ι)) ↦
        (Fintype.card ι : ℝ≥0∞) / j * P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ a * E ω})
        (Fintype.card ι) (Finset.mem_Icc.2 ⟨Fintype.card_pos, le_rfl⟩))
      rw [ENNReal.div_self hK (ENNReal.natCast_ne_top _), one_mul]
    · rw [h_one, htail _ hka, div_eq_mul_inv, inv_inv, mul_assoc]
  -- (iv) the best boosting factor `b₀ = (κ α ^ κ)⁻¹`, at which `κ α b₀ = α ^ (1 - κ)`
  set b₀ := (k * α ^ κ)⁻¹ with hb₀_def
  have hαk0 : α ^ κ ≠ 0 := (ENNReal.rpow_pos hα0 hαtop).ne'
  have hαktop : α ^ κ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hκ0.le hαtop
  have hb₀1 : 1 ≤ b₀ := ENNReal.one_le_inv.2 (by
    calc k * α ^ κ ≤ 1 * 1 := mul_le_mul' (ENNReal.ofReal_le_one.2 hκ1.le)
          (ENNReal.rpow_le_one hα1.le hκ0.le)
      _ = 1 := one_mul 1)
  have hb₀k : α * b₀ * k = α ^ (1 - κ) := by
    rw [hb₀_def, ENNReal.mul_inv (Or.inl hk0) (Or.inl hktop), ENNReal.rpow_sub _ _ hα0.ne' hαtop,
      ENNReal.rpow_one, div_eq_mul_inv]
    calc α * (k⁻¹ * (α ^ κ)⁻¹) * k = α * (α ^ κ)⁻¹ * (k⁻¹ * k) := by ring
      _ = α * (α ^ κ)⁻¹ := by rw [ENNReal.inv_mul_cancel hk0 hktop, mul_one]
  have hkαb₀ : (k * α * b₀) ^ (1 - κ)⁻¹ = α := by
    rw [show k * α * b₀ = α * b₀ * k by ring, hb₀k, ENNReal.rpow_rpow_inv hr.ne']
  have hb₀k1 : α * b₀ * k ≤ 1 := hb₀k ▸ ENNReal.rpow_le_one hα1.le hr.le
  refine ⟨h1, h2, h3, ?_, fun b hb ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, (h3 b₀ hb₀1 hb₀k1).1, (h3 b₀ hb₀1 hb₀k1).2, hkαb₀]
  · -- a larger boosting factor violates (8) at `x = 1`
    rw [Set.mem_ofPred_eq] at hb
    have hP1 : P {ω | 1 ≤ α * b * E ω} ≤ α := by
      refine le_trans ?_ ((le_iSup₂ (f := fun (j : ℕ) (_ : j ∈ Icc 1 (Fintype.card ι)) ↦
        (Fintype.card ι : ℝ≥0∞) / j * P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * b * E ω})
        (Fintype.card ι) (Finset.mem_Icc.2 ⟨Fintype.card_pos, le_rfl⟩)).trans hb)
      rw [ENNReal.div_self hK (ENNReal.natCast_ne_top _), one_mul]
    by_contra hlt
    rw [not_le] at hlt
    have hαk0' : α * k ≠ 0 := mul_ne_zero hα0.ne' hk0
    have hαktop' : α * k ≠ ∞ := ENNReal.mul_ne_top hαtop hktop
    -- `b' = min b (α κ)⁻¹` is a larger boosting factor that still satisfies `α b' κ ≤ 1`
    set b' := min b (α * k)⁻¹
    have hb₀lt : b₀ < (α * k)⁻¹ := by
      rw [← one_div, ENNReal.lt_div_iff_mul_lt (Or.inl hαk0') (Or.inl hαktop'),
        show b₀ * (α * k) = α * b₀ * k by ring, hb₀k]
      exact ENNReal.rpow_lt_one hα1 hr
    have hb' : b₀ < b' := lt_min hlt hb₀lt
    have hb'k : α * b' * k ≤ 1 := by
      calc α * b' * k = b' * (α * k) := by ring
        _ ≤ (α * k)⁻¹ * (α * k) := mul_le_mul_left (min_le_right _ _) _
        _ = 1 := ENNReal.inv_mul_cancel hαk0' hαktop'
    have hlt' : α < P {ω | 1 ≤ α * b' * E ω} := by
      rw [(h3 b' (hb₀1.trans hb'.le) hb'k).2]
      calc α = (k * α * b₀) ^ (1 - κ)⁻¹ := hkαb₀.symm
        _ < (k * α * b') ^ (1 - κ)⁻¹ := ENNReal.rpow_lt_rpow ((ENNReal.mul_lt_mul_iff_right
          (mul_ne_zero hk0 hα0.ne') (ENNReal.mul_ne_top hktop hαtop)).2 hb') (inv_pos.2 hr)
    refine (hlt'.trans_le ((measure_mono fun ω hω ↦ ?_).trans hP1)).false
    exact le_trans hω (mul_le_mul_left (mul_le_mul_right (min_le_left _ _) α) _)

end Wang2022False
