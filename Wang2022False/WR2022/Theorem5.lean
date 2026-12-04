/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Wang2022False.ForLMLExplore.EValues.MultipleTesting.EClosure
public import Wang2022False.WR2022.Defs

/-!
# The optimality of e-BH

[WR22, Theorem 5]: among the procedures `𝒢(φ)` of increasing transforms `φ`, e-BH applied to
`φ (e k)` at level `1`, those that control the false discovery rate at level `α` for all
configurations of e-values reject no more than e-BH at level `α`.

The proof builds, for `1 ≤ r ≤ K` and `K / r ≤ m < ∞` with `K / r ≤ φ m`, a configuration of `K`
null e-values on `Fin (K + 1)`: with probability `1 - q`, all e-values are `0`, and otherwise, for
`g ∈ Fin K` chosen uniformly, the e-values of the `r` hypotheses `k` with `σ k - g` in a fixed set
`W ⊆ Fin K` of size `r` are `m` and the others `0`, for a bijection `σ : ι ≃ Fin K`. Each e-value
has mean `q * r * m / K`, which is `1` for `q = K / (r * m)`, and `𝒢(φ)` rejects `r` true nulls
with probability `q`, so its false discovery rate is at least `q`
(`Wang2022False.div_mul_le_of_forall_lintegral_fdp_le`). If `𝒢(φ)` rejected some `i` outside of
e-BH at level `α`, the value `m = max (e i) (K / r)`, for the number `r` of rejections of `𝒢(φ)`,
would give `q > α`.

## Main statements

* `Wang2022False.div_mul_le_of_forall_lintegral_fdp_le`: the configuration of the proof.
* `Wang2022False.theorem_5`: the optimality of e-BH.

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

/-- **The configuration of the proof of the optimality of e-BH** [WR22, proof of Theorem 5]: if
the procedure `𝒢(φ)`, e-BH at level `1` applied to `φ (E k)`, has false discovery rate at most
`α` for all configurations of e-values, then `K / (r * m) ≤ α` for all `1 ≤ r ≤ K` and
`K / r ≤ m < ∞` with `K / r ≤ φ m`. The configuration has `K` true nulls, `r` of which have the
e-value `m` with probability `K / (r * m)`, the others `0`. -/
lemma div_mul_le_of_forall_lintegral_fdp_le {φ : ℝ≥0∞ → ℝ≥0∞} {α : ℝ≥0∞}
    (hFDR : ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (E : ι → Ω' → ℝ≥0∞) (N : Finset ι), (∀ k, Measurable (E k)) →
      (∀ k ∈ N, ∫⁻ ω, E k ω ∂P' ≤ 1) → ∫⁻ ω, fdp N (eBH (fun k ↦ φ (E k ω)) 1) ∂P' ≤ α)
    {r : ℕ} (hr : 1 ≤ r) (hrK : r ≤ Fintype.card ι) {m : ℝ≥0∞}
    (hKm : (Fintype.card ι : ℝ≥0∞) / r ≤ m) (hm : m ≠ ∞)
    (hφm : (Fintype.card ι : ℝ≥0∞) / r ≤ φ m) :
    (Fintype.card ι : ℝ≥0∞) / (r * m) ≤ α := by
  set K := Fintype.card ι
  have : NeZero K := ⟨by omega⟩
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hKt : (K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top K
  have hr0 : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hrt : (r : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top r
  have hm0 : m ≠ 0 := ((ENNReal.div_pos hK0 hrt).trans_le hKm).ne'
  have hrm0 : (r : ℝ≥0∞) * m ≠ 0 := mul_ne_zero hr0 hm0
  have hrmt : (r : ℝ≥0∞) * m ≠ ∞ := ENNReal.mul_ne_top hrt hm
  set q := (K : ℝ≥0∞) / (r * m) with hq
  have hq1 : q ≤ 1 := by
    rw [hq, ENNReal.div_le_iff hrm0 hrmt, one_mul]
    rw [ENNReal.div_le_iff hr0 hrt] at hKm
    rwa [mul_comm]
  -- The window `W ⊆ Fin K` of size `r`, and a bijection `σ : ι ≃ Fin K`.
  obtain ⟨W, -, hW⟩ := exists_subset_card_eq (s := (univ : Finset (Fin K))) (n := r)
    (by rwa [card_univ, Fintype.card_fin])
  let σ : ι ≃ Fin K := Fintype.equivFin ι
  have hcount_g (k : ι) : #{g : Fin K | σ k - g ∈ W} = r := by
    rw [← hW]
    refine card_nbij' (fun g ↦ σ k - g) (fun w ↦ σ k - w) (fun g hg ↦ ?_) (fun w hw ↦ ?_)
      (fun g _ ↦ ?_) (fun w _ ↦ ?_)
    · simpa using hg
    · simpa using hw
    · simp
    · simp
  have hcount_k (g : Fin K) : #{k : ι | σ k - g ∈ W} = r := by
    rw [← hW]
    refine card_nbij' (fun k ↦ σ k - g) (fun w ↦ σ.symm (w + g)) (fun k hk ↦ ?_) (fun w hw ↦ ?_)
      (fun k _ ↦ ?_) (fun w _ ↦ ?_)
    · simpa using hk
    · simpa using hw
    · simp
    · simp
  -- The configuration: no rejection with probability `1 - q`, else a uniform window.
  let P' : Measure (Fin (K + 1)) :=
    (1 - q) • Measure.dirac 0 + ∑ g : Fin K, (q / K) • Measure.dirac g.succ
  let E : ι → Fin (K + 1) → ℝ≥0∞ := fun k ↦
    Fin.cases (motive := fun _ ↦ ℝ≥0∞) 0 fun g ↦ if σ k - g ∈ W then m else 0
  have hint (f : Fin (K + 1) → ℝ≥0∞) :
      ∫⁻ x, f x ∂P' = (1 - q) * f 0 + ∑ g : Fin K, q / K * f g.succ := by
    simp [P', lintegral_add_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
      lintegral_dirac]
  have : IsProbabilityMeasure P' := by
    constructor
    rw [← lintegral_one, hint]
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_div_cancel hK0 hKt, tsub_add_cancel_of_le hq1]
  -- Each e-value has mean `1`.
  have hE1 (k : ι) : ∫⁻ x, E k x ∂P' ≤ 1 := by
    rw [hint]
    simp only [E, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, mul_ite, ← sum_filter,
      sum_const, hcount_g, nsmul_eq_mul]
    refine le_of_eq ?_
    calc (r : ℝ≥0∞) * (q / K * m) = q * (r * m) / K := by
          simp only [div_eq_mul_inv]
          ring
      _ = 1 := by rw [hq, ENNReal.div_mul_cancel hrm0 hrmt, ENNReal.div_self hK0 hKt]
  -- Outside of `0`, `𝒢(φ)` rejects the `r` hypotheses of the window, all true nulls.
  have hfdp (g : Fin K) : fdp univ (eBH (fun k ↦ φ (E k g.succ)) 1) = 1 := by
    have hsub : ({k | σ k - g ∈ W} : Finset ι) ⊆ eBH (fun k ↦ φ (E k g.succ)) 1 := by
      refine IsSelfConsistent.subset_eBH (isSelfConsistent_iff.2 fun k hk ↦ ?_)
      rw [hcount_k g, one_mul]
      simp only [E, Fin.cases_succ, ite_eq_left (mem_filter.1 hk).2]
      rw [ENNReal.div_le_iff hr0 hrt] at hφm
      rwa [mul_comm]
    refine fdp_eq_one (subset_univ _) (Finset.Nonempty.mono hsub ?_)
    rw [← card_pos, hcount_k g]
    omega
  have hge : q ≤ ∫⁻ x, fdp univ (eBH (fun k ↦ φ (E k x)) 1) ∂P' := by
    rw [hint]
    simp only [hfdp, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_div_cancel hK0 hKt]
    exact le_add_self
  exact hge.trans (hFDR (Fin (K + 1)) P' E univ (fun _ ↦ .of_discrete) fun k _ ↦ hE1 k)

/-- **The optimality of e-BH** [WR22, Theorem 5]: let `φ` be an increasing transform and
`α ∈ (0, 1)`. If `𝒢(φ)` has false discovery rate at most `α` for all configurations of e-values
(every probability space, every set `N` of true nulls and all measurable e-values of the true
nulls), then `𝒢(φ) ⊆ 𝒢(α)` at every vector of e-values. The proof uses of `φ` only that it is
monotone. -/
theorem theorem_5 {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : IsIncreasingTransform φ) {α : ℝ≥0∞} (hα0 : 0 < α)
    (hα1 : α < 1)
    (hFDR : ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (E : ι → Ω' → ℝ≥0∞) (N : Finset ι), (∀ k, Measurable (E k)) →
      (∀ k ∈ N, ∫⁻ ω, E k ω ∂P' ≤ 1) → ∫⁻ ω, fdp N (eBH (fun k ↦ φ (E k ω)) 1) ∂P' ≤ α)
    (e : ι → ℝ≥0∞) :
    eBH (fun k ↦ φ (e k)) 1 ⊆ eBH e α := by
  -- The rejection set `R` of `𝒢(φ)` is self-consistent for `e` at level `α`.
  refine IsSelfConsistent.subset_eBH (isSelfConsistent_iff.2 fun i hi ↦ ?_)
  set R := eBH (fun k ↦ φ (e k)) 1
  by_contra hlt
  rw [not_le] at hlt
  have hr : 1 ≤ #R := card_pos.2 ⟨i, hi⟩
  have : Nonempty ι := ⟨i⟩
  have hK0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hKt : (Fintype.card ι : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hr0 : (#R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hrt : (#R : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hα : α ≠ ∞ := (hα1.trans ENNReal.one_lt_top).ne
  have hαr0 : α * #R ≠ 0 := mul_ne_zero hα0.ne' hr0
  have hαrt : α * #R ≠ ∞ := ENNReal.mul_ne_top hα hrt
  -- `m = max (e i) (K / r)` is below `K / (α * r)`.
  have hei : e i < Fintype.card ι / (α * #R) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hαr0) (Or.inl hαrt)]
    calc e i * (α * #R) = α * #R * e i := by ring
      _ < Fintype.card ι := hlt
  have hKr : (Fintype.card ι : ℝ≥0∞) / #R < Fintype.card ι / (α * #R) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hαr0) (Or.inl hαrt)]
    calc (Fintype.card ι : ℝ≥0∞) / #R * (α * #R) = Fintype.card ι * α := by
          rw [mul_comm α, ← mul_assoc, ENNReal.div_mul_cancel hr0 hrt]
      _ < Fintype.card ι * 1 := ENNReal.mul_lt_mul_right hK0 hKt hα1
      _ = Fintype.card ι := mul_one _
  set m := max (e i) ((Fintype.card ι : ℝ≥0∞) / #R)
  have hm_lt : m < Fintype.card ι / (α * #R) := max_lt hei hKr
  have hm_top : m ≠ ∞ := hm_lt.ne_top
  have hm0 : m ≠ 0 := ((ENNReal.div_pos hK0 hrt).trans_le (le_max_right _ _)).ne'
  -- `𝒢(φ)` rejects `i`, so `K / r ≤ φ (e i) ≤ φ m`.
  have hφm : (Fintype.card ι : ℝ≥0∞) / #R ≤ φ m := by
    refine le_trans (ENNReal.div_le_of_le_mul ?_) (hφ.strictMono.monotone (le_max_left _ _))
    calc (Fintype.card ι : ℝ≥0∞) ≤ 1 * #R * φ (e i) :=
          isSelfConsistent_iff.1 isSelfConsistent_eBH i hi
      _ = φ (e i) * #R := by ring
  have hle := div_mul_le_of_forall_lintegral_fdp_le hFDR hr (card_le_univ R) (le_max_right _ _)
    hm_top hφm
  refine absurd hle (not_le.2 ?_)
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (mul_ne_zero hr0 hm0))
    (Or.inl (ENNReal.mul_ne_top hrt hm_top))]
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hαr0) (Or.inl hαrt)] at hm_lt
  calc α * (#R * m) = m * (α * #R) := by ring
    _ < Fintype.card ι := hm_lt

end Wang2022False
