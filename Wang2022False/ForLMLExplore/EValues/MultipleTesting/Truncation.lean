/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.EBH

/-!
# The truncation of e-values to the grid of e-BH

For `K` hypotheses, the e-BH procedure at level `α` only compares the products `α * e i` with the
grid `K / 𝒦 = {K / j | 1 ≤ j ≤ K}`: it rejects `i` when `α * e i` is at least `K / k*`, for the
number `k*` of rejections. The truncation `T` [WR22, (7)] rounds a value down to this grid, or to
`0` below it: `T x` is the largest element of `K / 𝒦 ∪ {0}` that is at most `x`, that is
`T x = K / ⌈K / x⌉` for `x ≥ 1` and `T x = 0` for `x < 1`, with `T ∞ = K`.

The truncation decides how far e-values can be boosted before e-BH: whatever the dependence of
the statistics `E k`, e-BH at level `α` has false discovery rate at most
`(∑ k ∈ N, 𝔼[T (α * E k)]) / K` for the true nulls `N` [WR22, Theorem 3], so at most
`#N * α / K` when the boosted e-values satisfy `𝔼[T (α * E k)] ≤ α` [WR22, (9), Theorem 2]. The
layer-cake formula `T x = 𝟙{1 ≤ x} + ∑_{j=1}^{K-1} K / (j * (j + 1)) * 𝟙{K / j ≤ x}` computes
`𝔼[T X]` from the tails of `X`; `LMLExplore.EValues.MultipleTesting.BenjaminiYekutieli` applies
it to p-variables.

## Main definitions

* `ProbabilityTheory.eBHTruncation K x`: the truncation `T` of `x` to the grid of `K` hypotheses.

## Main statements

* `ProbabilityTheory.eBHTruncation_le`, `ProbabilityTheory.div_le_eBHTruncation`,
  `ProbabilityTheory.monotone_eBHTruncation`: `T x ≤ x`, `T x` is at least every grid point below
  `x`, and `T` is monotone.
* `ProbabilityTheory.eBHTruncation_eq_add_sum`, `ProbabilityTheory.lintegral_eBHTruncation`: the
  layer-cake formulas for `T` and for `𝔼[T X]`.
* `ProbabilityTheory.div_card_eBH_le_eBHTruncation`: a hypothesis rejected by e-BH has
  `K / k* ≤ T (α * e k)`.
* `ProbabilityTheory.fdp_eBH_le_sum_eBHTruncation`,
  `ProbabilityTheory.lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation`: the false discovery
  proportion and the false discovery rate of e-BH under arbitrary dependence [WR22, Theorem 3].

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {K : ℕ} {x : ℝ≥0∞}

/-- **The truncation to the grid of e-BH** [WR22, (7)]: for `K` hypotheses, the largest element
of `{K / j | 1 ≤ j ≤ K} ∪ {0}` that is at most `x`. It is `K / ⌈K / x⌉` for `1 ≤ x < ∞`, `0` for
`x < 1` and `K` for `x = ∞`. -/
noncomputable def eBHTruncation (K : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  sSup {y | y ∈ insert 0 ((fun j : ℕ ↦ (K : ℝ≥0∞) / j) '' Set.Icc 1 K) ∧ y ≤ x}

lemma eBHTruncation_def (K : ℕ) (x : ℝ≥0∞) :
    eBHTruncation K x =
      sSup {y | y ∈ insert 0 ((fun j : ℕ ↦ (K : ℝ≥0∞) / j) '' Set.Icc 1 K) ∧ y ≤ x} :=
  (rfl)

/-! ### Basic properties -/

/-- The truncation rounds down: `T x ≤ x`. -/
lemma eBHTruncation_le (K : ℕ) (x : ℝ≥0∞) : eBHTruncation K x ≤ x :=
  sSup_le fun _ hy ↦ hy.2

/-- The truncation of `x` is at least every grid point `K / j ≤ x`, for `1 ≤ j ≤ K`. -/
lemma div_le_eBHTruncation {j : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K) (h : (K : ℝ≥0∞) / j ≤ x) :
    (K : ℝ≥0∞) / j ≤ eBHTruncation K x :=
  le_sSup ⟨Set.mem_insert_of_mem _ ⟨j, ⟨hj, hjK⟩, rfl⟩, h⟩

lemma monotone_eBHTruncation (K : ℕ) : Monotone (eBHTruncation K) := fun _ _ hxy ↦
  sSup_le_sSup fun _ hz ↦ ⟨hz.1, hz.2.trans hxy⟩

@[fun_prop]
lemma measurable_eBHTruncation (K : ℕ) : Measurable (eBHTruncation K) :=
  (monotone_eBHTruncation K).measurable

/-- The grid points `K / j`, `1 ≤ j ≤ K`, are at least `1`. -/
private lemma one_le_div_of_le {j : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K) : 1 ≤ (K : ℝ≥0∞) / j := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.2 (by omega)))
    (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact Nat.cast_le.2 hjK

/-- Below `1`, the truncation is `0`. -/
lemma eBHTruncation_of_lt_one (hx : x < 1) : eBHTruncation K x = 0 := by
  refine le_antisymm (sSup_le fun y hy ↦ ?_) zero_le
  obtain ⟨hy, hyx⟩ := hy
  rcases hy with rfl | ⟨j, ⟨hj, hjK⟩, rfl⟩
  · exact le_rfl
  · exact absurd ((one_le_div_of_le hj hjK).trans hyx) (not_le.2 hx)

/-- For no hypothesis, the truncation is `0`. -/
@[simp]
lemma eBHTruncation_zero_left (x : ℝ≥0∞) : eBHTruncation 0 x = 0 := by
  refine le_antisymm (sSup_le fun y hy ↦ ?_) zero_le
  rcases hy.1 with rfl | ⟨j, _, rfl⟩
  · exact le_rfl
  · simp

/-! ### The layer-cake formula -/

/-- The consecutive grid points `K / j` and `K / (j + 1)` differ by `K / (j * (j + 1))`. -/
private lemma div_mul_add_div_succ (K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (K : ℝ≥0∞) / (j * (j + 1)) + K / (j + 1) = K / j := by
  have hj0 : (j : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hj1 : (j : ℝ≥0∞) + 1 ≠ 0 := by positivity
  rw [← ENNReal.mul_div_mul_left (K : ℝ≥0∞) ((j : ℝ≥0∞) + 1) hj0 (ENNReal.natCast_ne_top _),
    ENNReal.div_add_div_same, ← ENNReal.mul_div_mul_left (K : ℝ≥0∞) (j : ℝ≥0∞) hj1
      (by finiteness)]
  congr 1 <;> ring

/-- The sum of the gaps between the grid points `K / j` for `a ≤ j < b` telescopes. -/
private lemma sum_Ico_div_mul_add_div (K : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Ico a b, (K : ℝ≥0∞) / (j * (j + 1)) + K / b = K / a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, add_assoc, Nat.cast_add_one,
      div_mul_add_div_succ K (ha.trans hab), ih]

/-- **The layer-cake formula for the truncation** [WR22, proof of Proposition 4]: for `K ≠ 0`,
`T x = 𝟙{1 ≤ x} + ∑_{j=1}^{K-1} K / (j * (j + 1)) * 𝟙{K / j ≤ x}`. -/
lemma eBHTruncation_eq_add_sum (hK : K ≠ 0) (x : ℝ≥0∞) :
    eBHTruncation K x = (if 1 ≤ x then 1 else 0) +
      ∑ j ∈ Ico 1 K, if (K : ℝ≥0∞) / j ≤ x then (K : ℝ≥0∞) / (j * (j + 1)) else 0 := by
  rcases lt_or_ge x 1 with hx | hx
  · rw [eBHTruncation_of_lt_one hx, ite_eq_right (not_le.2 hx), zero_add, eq_comm]
    refine sum_eq_zero fun j hj ↦ ite_eq_right fun h ↦ ?_
    exact not_le.2 hx ((one_le_div_of_le (mem_Ico.1 hj).1 (mem_Ico.1 hj).2.le).trans h)
  -- `j₀` is the least `j ≥ 1` with `K / j ≤ x`, and `T x = K / j₀`.
  have hex : ∃ j : ℕ, 1 ≤ j ∧ (K : ℝ≥0∞) / j ≤ x :=
    ⟨K, Nat.one_le_iff_ne_zero.2 hK, by
      rwa [ENNReal.div_self (Nat.cast_ne_zero.2 hK) (ENNReal.natCast_ne_top _)]⟩
  classical
  set j₀ := Nat.find hex with hj₀
  obtain ⟨hj₀1, hj₀x⟩ : 1 ≤ j₀ ∧ (K : ℝ≥0∞) / j₀ ≤ x := Nat.find_spec hex
  have hj₀K : j₀ ≤ K := Nat.find_min' hex ⟨Nat.one_le_iff_ne_zero.2 hK, by
    rwa [ENNReal.div_self (Nat.cast_ne_zero.2 hK) (ENNReal.natCast_ne_top _)]⟩
  have hiff {j : ℕ} (hj : 1 ≤ j) : (K : ℝ≥0∞) / j ≤ x ↔ j₀ ≤ j :=
    ⟨fun h ↦ Nat.find_min' hex ⟨hj, h⟩,
      fun h ↦ (ENNReal.div_le_div_left (Nat.cast_le.2 h) _).trans hj₀x⟩
  have hT : eBHTruncation K x = K / j₀ := by
    refine le_antisymm (sSup_le fun y hy ↦ ?_) (div_le_eBHTruncation hj₀1 hj₀K hj₀x)
    obtain ⟨hy, hyx⟩ := hy
    rcases hy with rfl | ⟨j, ⟨hj1, _⟩, rfl⟩
    · exact zero_le
    · exact ENNReal.div_le_div_left (Nat.cast_le.2 ((hiff hj1).1 hyx)) _
  rw [hT, ite_eq_left hx, ← sum_filter, ← sum_Ico_div_mul_add_div K hj₀1 hj₀K,
    ENNReal.div_self (Nat.cast_ne_zero.2 hK) (ENNReal.natCast_ne_top _), add_comm]
  congr 2
  ext j
  simp only [mem_filter, mem_Ico]
  constructor
  · rintro ⟨h, hjK⟩
    exact ⟨⟨hj₀1.trans h, hjK⟩, (hiff (hj₀1.trans h)).2 h⟩
  · rintro ⟨⟨hj1, hjK⟩, h⟩
    exact ⟨(hiff hj1).1 h, hjK⟩

/-- **The layer-cake formula for the expected truncation** [WR22, proof of Proposition 4]: for
`K ≠ 0` and an a.e.-measurable `X`,
`𝔼[T X] = P (1 ≤ X) + ∑_{j=1}^{K-1} K / (j * (j + 1)) * P (K / j ≤ X)`. -/
lemma lintegral_eBHTruncation {P : Measure Ω} (hK : K ≠ 0) {X : Ω → ℝ≥0∞}
    (hX : AEMeasurable X P) :
    ∫⁻ ω, eBHTruncation K (X ω) ∂P = P {ω | 1 ≤ X ω} +
      ∑ j ∈ Ico 1 K, (K : ℝ≥0∞) / (j * (j + 1)) * P {ω | (K : ℝ≥0∞) / j ≤ X ω} := by
  have hind (a c : ℝ≥0∞) :
      (fun ω ↦ if a ≤ X ω then c else 0) = {ω | a ≤ X ω}.indicator (fun _ ↦ c) := by
    ext ω
    simp [Set.indicator_apply]
  have hnm (a : ℝ≥0∞) : NullMeasurableSet {ω | a ≤ X ω} P :=
    nullMeasurableSet_le aemeasurable_const hX
  simp_rw [eBHTruncation_eq_add_sum hK]
  rw [lintegral_add_left' (by rw [hind]; exact aemeasurable_const.indicator₀ (hnm 1)),
    lintegral_finsetSum' _ fun j _ ↦ by rw [hind]; exact aemeasurable_const.indicator₀ (hnm _)]
  simp_rw [hind, lintegral_indicator_const₀ (hnm _), one_mul]

/-! ### The false discovery rate of e-BH under arbitrary dependence -/

section EBH

variable [Fintype ι] {e : ι → ℝ≥0∞} {α : ℝ≥0∞} {k : ι}

/-- **A rejected e-value is at least the truncated threshold** [WR22, proof of Theorem 3]: if e-BH
at level `α` rejects `k`, then `K / k* ≤ T (α * e k)`, with `k*` the number of rejections. -/
lemma div_card_eBH_le_eBHTruncation (hk : k ∈ eBH e α) :
    (Fintype.card ι : ℝ≥0∞) / #(eBH e α) ≤ eBHTruncation (Fintype.card ι) (α * e k) := by
  have hpos : 0 < #(eBH e α) := card_pos.2 ⟨k, hk⟩
  refine div_le_eBHTruncation hpos ((card_le_univ _).trans_eq rfl) ?_
  refine ENNReal.div_le_of_le_mul ?_
  calc (Fintype.card ι : ℝ≥0∞) ≤ α * #(eBH e α) * e k := mem_eBH_iff_le_mul_card.1 hk
    _ = α * e k * #(eBH e α) := by ring

/-- **The false discovery proportion of e-BH under arbitrary dependence** [WR22, proof of
Theorem 3]: for every level `α` and every set `N` of true nulls,
`fdp N (eBH e α) ≤ (∑ k ∈ N, T (α * e k)) / K`. -/
lemma fdp_eBH_le_sum_eBHTruncation [DecidableEq ι] (e : ι → ℝ≥0∞) (α : ℝ≥0∞) (N : Finset ι) :
    fdp N (eBH e α) ≤ (∑ k ∈ N, eBHTruncation (Fintype.card ι) (α * e k)) / Fintype.card ι := by
  rw [fdp_eq_sum_inv_card, ENNReal.sum_div]
  calc ∑ _ ∈ eBH e α ∩ N, (#(eBH e α) : ℝ≥0∞)⁻¹
      ≤ ∑ k ∈ eBH e α ∩ N, eBHTruncation (Fintype.card ι) (α * e k) / Fintype.card ι := by
        refine sum_le_sum fun k hk ↦ ?_
        have : Nonempty ι := ⟨k⟩
        have hK : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
        rw [ENNReal.le_div_iff_mul_le (Or.inl hK) (Or.inl (ENNReal.natCast_ne_top _)),
          ← ENNReal.div_eq_inv_mul]
        exact div_card_eBH_le_eBHTruncation (mem_inter.1 hk).1
    _ ≤ ∑ k ∈ N, eBHTruncation (Fintype.card ι) (α * e k) / Fintype.card ι :=
        sum_le_sum_of_subset inter_subset_right

/-- **The false discovery rate of e-BH under arbitrary dependence** [WR22, Theorem 3]: for
statistics `E k` with any dependence, a.e.-measurable for the true nulls `N`, and every level
`α`, e-BH has false discovery rate at most `(∑ k ∈ N, 𝔼[T (α * E k)]) / K`. -/
lemma lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation [DecidableEq ι] {P : Measure Ω}
    {E : ι → Ω → ℝ≥0∞} {N : Finset ι} (hE : ∀ k ∈ N, AEMeasurable (E k) P) (α : ℝ≥0∞) :
    ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P ≤
      (∑ k ∈ N, ∫⁻ ω, eBHTruncation (Fintype.card ι) (α * E k ω) ∂P) / Fintype.card ι := by
  calc ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P
      ≤ ∫⁻ ω, (∑ k ∈ N, eBHTruncation (Fintype.card ι) (α * E k ω)) *
          (Fintype.card ι : ℝ≥0∞)⁻¹ ∂P :=
        lintegral_mono fun ω ↦ (fdp_eBH_le_sum_eBHTruncation (E · ω) α N).trans_eq
          (div_eq_mul_inv _ _)
    _ = (∑ k ∈ N, ∫⁻ ω, eBHTruncation (Fintype.card ι) (α * E k ω) ∂P) / Fintype.card ι := by
        have hT : ∀ k ∈ N,
            AEMeasurable (fun ω ↦ eBHTruncation (Fintype.card ι) (α * E k ω)) P := fun k hk ↦
          (measurable_eBHTruncation _).comp_aemeasurable ((hE k hk).const_mul α)
        have hsum : AEMeasurable
            (fun ω ↦ ∑ k ∈ N, eBHTruncation (Fintype.card ι) (α * E k ω)) P :=
          Finset.aemeasurable_fun_sum N hT
        rw [lintegral_mul_const'' _ hsum, lintegral_finsetSum' _ hT, div_eq_mul_inv]

end EBH

end ProbabilityTheory
