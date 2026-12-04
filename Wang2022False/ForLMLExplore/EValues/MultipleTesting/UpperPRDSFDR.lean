/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.Threshold
public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.Truncation
public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.UpperPRDS

/-!
# The false discovery rate of e-BH under PRDS

If the statistics `E k` fed to e-BH at level `α` are PRDS on the true nulls `N`
(`ProbabilityTheory.IsUpperPRDS`), its false discovery rate is at most
`K⁻¹ ∑_{k ∈ N} max_{1 ≤ j ≤ K} K / j * P (K / j ≤ α * E k)` [WR22, Theorem 4]. For e-values,
`K / j * P (K / j ≤ α * E k) ≤ α * 𝔼[E k]` by Markov's inequality, and the bound is at most
`α * #N / K`, as under arbitrary dependence; it is sharper, and allows a larger boosting of the
e-values, than the bound `K⁻¹ ∑_{k ∈ N} 𝔼[T (α * E k)]` under arbitrary dependence
(`ProbabilityTheory.lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation`).

The proof writes the false discovery rate through the threshold `t = K / (α * max k* 1)` of e-BH
as `α / K * ∑_{k ∈ N} 𝔼[t * 𝟙{t ≤ E k}]` (`ProbabilityTheory.lintegral_fdp_eBH_eq`). The
threshold is a nonincreasing function of the statistics and lies on the grid `α⁻¹ * K / 𝒦`, so
`t ≤ E k` exactly when `t ≤ T (α * E k) / α`, and the lemma of Blanchard and Roquain for upper
tails (`ProbabilityTheory.IsUpperPRDS.lintegral_indicator_le_iSup_mul`) bounds each term by
`sup_x x * P (x ≤ T (α * E k) / α)`. The truncation `T (α * E k)` takes its values on the grid
`K / 𝒦 ∪ {0}`, where the supremum is attained.

## Main statements

* `ProbabilityTheory.eBHTruncation_mem`, `ProbabilityTheory.eBHTruncation_le_natCast`: the
  truncation takes its values on the grid `K / 𝒦 ∪ {0}`, and is at most `K`.
* `ProbabilityTheory.iSup_mul_measure_le_eBHTruncation`: `sup_y y * P (y ≤ T Z)` is the maximum of
  `K / j * P (K / j ≤ Z)` over `1 ≤ j ≤ K` [WR22, proof of Theorem 4].
* `ProbabilityTheory.IsUpperPRDS.lintegral_fdp_eBH_le`: the false discovery rate of e-BH under
  PRDS [WR22, Theorem 4].

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The values of the truncation -/

/-- **The truncation lies on the grid**: `T x` is `0` or one of the grid points `K / j`,
`1 ≤ j ≤ K`. -/
lemma eBHTruncation_mem (K : ℕ) (x : ℝ≥0∞) :
    eBHTruncation K x ∈ insert 0 ((fun j : ℕ ↦ (K : ℝ≥0∞) / j) '' Set.Icc 1 K) := by
  have hfin : {y | y ∈ insert 0 ((fun j : ℕ ↦ (K : ℝ≥0∞) / j) '' Set.Icc 1 K) ∧ y ≤ x}.Finite :=
    (((Set.finite_Icc 1 K).image _).insert 0).subset fun _ hy ↦ hy.1
  have hne : {y | y ∈ insert 0 ((fun j : ℕ ↦ (K : ℝ≥0∞) / j) '' Set.Icc 1 K) ∧ y ≤ x}.Nonempty :=
    ⟨0, Set.mem_insert _ _, zero_le⟩
  exact (hne.csSup_mem hfin).1

/-- **The truncation is at most `K`**, the largest grid point. -/
lemma eBHTruncation_le_natCast (K : ℕ) (x : ℝ≥0∞) : eBHTruncation K x ≤ K := by
  refine sSup_le fun y hy ↦ ?_
  rcases hy.1 with rfl | ⟨j, ⟨hj, -⟩, rfl⟩
  · exact zero_le
  · simpa using ENNReal.div_le_div_left (Nat.one_le_cast.2 hj) (K : ℝ≥0∞)

/-- **The tails of the truncation** [WR22, proof of Theorem 4]: for every random variable `Z`,
`sup_y y * P (y ≤ T Z)` is the maximum of `K / j * P (K / j ≤ Z)` over the grid points `K / j`,
`1 ≤ j ≤ K`, under every measure. Since `T Z` lies on the grid, `y ≤ T Z` exactly when the least
grid point above `y` is at most `Z`. -/
lemma iSup_mul_measure_le_eBHTruncation (K : ℕ) (Z : Ω → ℝ≥0∞) :
    ⨆ y, y * P {ω | y ≤ eBHTruncation K (Z ω)} =
      ⨆ j ∈ Icc 1 K, (K : ℝ≥0∞) / j * P {ω | (K : ℝ≥0∞) / j ≤ Z ω} := by
  -- `T z` is `0` or a grid point `K / i`.
  have hT (z : ℝ≥0∞) : eBHTruncation K z = 0 ∨
      ∃ i ∈ Icc 1 K, (K : ℝ≥0∞) / i = eBHTruncation K z := by
    rcases eBHTruncation_mem K z with h0 | ⟨i, hi, hiT⟩
    · exact Or.inl h0
    · exact Or.inr ⟨i, mem_Icc.2 hi, hiT⟩
  refine le_antisymm (iSup_le fun y ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp
    by_cases hS : ∃ j ∈ Icc 1 K, y ≤ (K : ℝ≥0∞) / j
    · -- The least grid point `K / j` above `y`, for the largest such `j`.
      obtain ⟨j, hj, hjmax⟩ := ({j ∈ Icc 1 K | y ≤ (K : ℝ≥0∞) / j} : Finset ℕ).exists_max_image id
        (by simpa [Finset.filter_nonempty_iff] using hS)
      rw [mem_filter] at hj
      refine le_iSup₂_of_le j hj.1 (mul_le_mul' hj.2 (measure_mono fun ω hω ↦ ?_))
      have hω : y ≤ eBHTruncation K (Z ω) := hω
      rcases hT (Z ω) with h0 | ⟨i, hi, hiT⟩
      · exact absurd (le_antisymm (hω.trans_eq h0) zero_le) hy0
      have hij : i ≤ j := hjmax i (mem_filter.2 ⟨hi, hω.trans_eq hiT.symm⟩)
      calc (K : ℝ≥0∞) / j ≤ K / i := ENNReal.div_le_div_left (Nat.cast_le.2 hij) _
        _ = eBHTruncation K (Z ω) := hiT
        _ ≤ Z ω := eBHTruncation_le K _
    · -- No grid point is above `y`, so neither is `T Z`.
      push Not at hS
      have hempty : {ω | y ≤ eBHTruncation K (Z ω)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω (hω : y ≤ eBHTruncation K (Z ω)) ↦ ?_
        rcases hT (Z ω) with h0 | ⟨i, hi, hiT⟩
        · exact hy0 (le_antisymm (hω.trans_eq h0) zero_le)
        · exact absurd (hω.trans_eq hiT.symm) (not_le.2 (hS i hi))
      simp [hempty]
  · have hj' := mem_Icc.1 hj
    exact le_iSup_of_le ((K : ℝ≥0∞) / j) (mul_le_mul_right
      (measure_mono fun ω hω ↦ div_le_eBHTruncation hj'.1 hj'.2 hω) _)

/-! ### The false discovery rate of e-BH under PRDS -/

variable [Fintype ι] [DecidableEq ι]

/-- **The FDR of e-BH under PRDS** [WR22, Theorem 4]: if the statistics `E k` fed to e-BH are
PRDS on the true nulls `N`, then e-BH at level `α` has false discovery rate at most
`K⁻¹ ∑_{k ∈ N} max_{1 ≤ j ≤ K} K / j * P (K / j ≤ α * E k)`, under every measure and for every
level `α`. [WR22, Theorem 4] states it for `α ∈ (0, 1)` and a probability measure. -/
lemma IsUpperPRDS.lintegral_fdp_eBH_le {E : ι → Ω → ℝ≥0∞} {N : Finset ι}
    (h : IsUpperPRDS E P N) (hE : ∀ k, Measurable (E k)) (α : ℝ≥0∞) :
    ∫⁻ ω, fdp N (eBH (E · ω) α) ∂P ≤
      (∑ k ∈ N, ⨆ j ∈ Icc 1 (Fintype.card ι), (Fintype.card ι : ℝ≥0∞) / j *
        P {ω | (Fintype.card ι : ℝ≥0∞) / j ≤ α * E k ω}) / Fintype.card ι := by
  set K := Fintype.card ι
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp [eBH_zero, fdp_empty_right]
  rcases eq_or_ne α ∞ with rfl | hα
  · -- At level `∞`, `T (∞ * E k) = K * 𝟙{E k ≠ 0}`, and the bound under arbitrary dependence is
    -- the term `j = 1` of the maximum.
    refine (lintegral_fdp_eBH_le_sum_lintegral_eBHTruncation (fun k _ ↦ (hE k).aemeasurable)
      ∞).trans ?_
    gcongr with k hk
    have : Nonempty ι := ⟨k⟩
    refine le_iSup₂_of_le 1 (mem_Icc.2 ⟨le_rfl, Fintype.card_pos⟩) ?_
    rw [Nat.cast_one, div_one, ← lintegral_indicator_const
      (measurableSet_le measurable_const ((hE k).const_mul ∞))]
    refine lintegral_mono fun ω ↦ ?_
    rcases eq_or_ne (E k ω) 0 with h0 | h0
    · rw [h0, mul_zero, eBHTruncation_of_lt_one zero_lt_one]
      exact zero_le
    · rw [ENNReal.top_mul h0, Set.indicator_of_mem (show ω ∈ {ω | (K : ℝ≥0∞) ≤ ∞ * E k ω} by
        simp [ENNReal.top_mul h0])]
      exact eBHTruncation_le_natCast K ∞
  -- The threshold `f x = K / (α * max k* 1)` of e-BH, and the rounding `g` to its grid.
  set f : (ι → ℝ≥0∞) → ℝ≥0∞ := fun x ↦ K / (α * max (#(eBH x α) : ℝ≥0∞) 1)
  set g : ℝ≥0∞ → ℝ≥0∞ := fun y ↦ eBHTruncation K (α * y) / α
  have hf : Antitone f := fun x y hxy ↦ ENNReal.div_le_div_left
    (mul_le_mul_right (max_le_max (Nat.cast_le.2 (card_le_card (eBH_mono le_rfl hxy))) le_rfl) _)
    _
  have hfm : Measurable f :=
    measurable_const.div (measurable_const.mul ((measurable_card_eBH α).max measurable_const))
  have hg : Monotone g := fun y z hyz ↦
    ENNReal.div_le_div_right (monotone_eBHTruncation K (mul_le_mul_right hyz α)) α
  -- The threshold is at most `E k` exactly when it is at most `T (α * E k) / α`.
  have hfg (x : ι → ℝ≥0∞) (k : ι) (z : ℝ≥0∞) : f x ≤ z ↔ f x ≤ g z := by
    have : Nonempty ι := ⟨k⟩
    have hmax : ((max #(eBH x α) 1 : ℕ) : ℝ≥0∞) = max (#(eBH x α) : ℝ≥0∞) 1 := by
      rw [Nat.mono_cast.map_max, Nat.cast_one]
    -- `α * f x = K / max k* 1` is a grid point.
    have hαf : f x * α = K / ((max #(eBH x α) 1 : ℕ) : ℝ≥0∞) := by
      change (K : ℝ≥0∞) / (α * max (#(eBH x α) : ℝ≥0∞) 1) * α = _
      rw [hmax, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hα₀) (Or.inl hα)]
      calc (K : ℝ≥0∞) * (α⁻¹ * (max (#(eBH x α) : ℝ≥0∞) 1)⁻¹) * α
          = K * (max (#(eBH x α) : ℝ≥0∞) 1)⁻¹ * (α⁻¹ * α) := by ring
        _ = K * (max (#(eBH x α) : ℝ≥0∞) 1)⁻¹ := by
          rw [ENNReal.inv_mul_cancel hα₀ hα, mul_one]
    have hle : max #(eBH x α) 1 ≤ K := max_le (card_le_univ _) Fintype.card_pos
    change f x ≤ z ↔ f x ≤ eBHTruncation K (α * z) / α
    constructor
    · intro hz
      rw [ENNReal.le_div_iff_mul_le (Or.inl hα₀) (Or.inl hα), hαf]
      refine div_le_eBHTruncation (le_max_right _ _) hle ?_
      rw [← hαf, mul_comm (f x)]
      exact mul_le_mul_right hz α
    · intro hz
      refine hz.trans ?_
      rw [ENNReal.div_le_iff hα₀ hα, mul_comm z]
      exact eBHTruncation_le K _
  -- The lemma of Blanchard and Roquain for upper tails bounds each term.
  have hterm (k : ι) (hk : k ∈ N) :
      ∫⁻ ω, (if f (E · ω) ≤ E k ω then f (E · ω) else 0) ∂P ≤
        α⁻¹ * ⨆ j ∈ Icc 1 K, (K : ℝ≥0∞) / j * P {ω | (K : ℝ≥0∞) / j ≤ α * E k ω} := by
    calc ∫⁻ ω, (if f (E · ω) ≤ E k ω then f (E · ω) else 0) ∂P
        = ∫⁻ ω, {ω | f (E · ω) ≤ g (E k ω)}.indicator (fun ω ↦ f (E · ω)) ω ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← hfg _ k]
      _ ≤ ⨆ x, x * P {ω | x ≤ g (E k ω)} :=
          h.lintegral_indicator_le_iSup_mul (Finset.mem_coe.2 hk) hE hf hfm hg
      _ ≤ α⁻¹ * ⨆ y, y * P {ω | y ≤ eBHTruncation K (α * E k ω)} := by
          refine iSup_le fun x ↦ ?_
          have hset : {ω | x ≤ g (E k ω)} = {ω | x * α ≤ eBHTruncation K (α * E k ω)} := by
            ext ω
            exact ENNReal.le_div_iff_mul_le (Or.inl hα₀) (Or.inl hα)
          rw [hset, ENNReal.mul_iSup]
          refine le_iSup_of_le (x * α) (le_of_eq ?_)
          calc x * P {ω | x * α ≤ eBHTruncation K (α * E k ω)}
              = x * P {ω | x * α ≤ eBHTruncation K (α * E k ω)} * (α⁻¹ * α) := by
                rw [ENNReal.inv_mul_cancel hα₀ hα, mul_one]
            _ = α⁻¹ * (x * α * P {ω | x * α ≤ eBHTruncation K (α * E k ω)}) := by ring
      _ = α⁻¹ * ⨆ j ∈ Icc 1 K, (K : ℝ≥0∞) / j * P {ω | (K : ℝ≥0∞) / j ≤ α * E k ω} := by
          rw [iSup_mul_measure_le_eBHTruncation]
  rw [lintegral_fdp_eBH_eq hE hα₀ hα N]
  calc α / K * ∑ k ∈ N, ∫⁻ ω, (if f (E · ω) ≤ E k ω then f (E · ω) else 0) ∂P
      ≤ α / K * ∑ k ∈ N,
          α⁻¹ * ⨆ j ∈ Icc 1 K, (K : ℝ≥0∞) / j * P {ω | (K : ℝ≥0∞) / j ≤ α * E k ω} := by
        gcongr with k hk
        exact hterm k hk
    _ = (∑ k ∈ N, ⨆ j ∈ Icc 1 K, (K : ℝ≥0∞) / j * P {ω | (K : ℝ≥0∞) / j ≤ α * E k ω}) / K := by
        rw [← Finset.mul_sum, div_eq_mul_inv, div_eq_mul_inv]
        calc α * (K : ℝ≥0∞)⁻¹ * (α⁻¹ * ∑ k ∈ N, ⨆ j ∈ Icc 1 K, (K : ℝ≥0∞) / j *
              P {ω | (K : ℝ≥0∞) / j ≤ α * E k ω})
            = (α * α⁻¹) * ((∑ k ∈ N, ⨆ j ∈ Icc 1 K, (K : ℝ≥0∞) / j *
              P {ω | (K : ℝ≥0∞) / j ≤ α * E k ω}) * (K : ℝ≥0∞)⁻¹) := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel hα₀ hα, one_mul]

end ProbabilityTheory
