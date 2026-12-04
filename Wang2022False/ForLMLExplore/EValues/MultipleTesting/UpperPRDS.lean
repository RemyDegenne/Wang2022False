/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.PRDS

/-!
# Positive regression dependence for e-values

E-values `E : ι → Ω → ℝ≥0∞` are positively regression dependent on a set `N` of hypotheses
(`ProbabilityTheory.IsUpperPRDS`) when, for every `i ∈ N` and every measurable lower set `D` of
vectors of e-values, the conditional probability `P (E ∈ D ∣ t ≤ E i)` is nonincreasing in `t`
[WR22, §3]. This is the PRDS condition of p-values (`ProbabilityTheory.IsPRDS`), flipped: it
conditions on the upper tails `t ≤ E i` of the e-value rather than on the lower tails `p i ≤ s`
of a p-value, and the e-values are PRDS exactly when the p-values `1 / E i` are [WR22, Fact 1]
(`ProbabilityTheory.isUpperPRDS_inv_iff`). Conditional probabilities on null events are avoided by
stating the condition with cross-multiplied products, as `ProbabilityTheory.IsPRDS` does.
[WR22, §3] asks for `t < ∞`; for a finite measure, the case `t = ∞` follows from it by continuity
from above.

The condition extends, by continuity from below and under every measure, from the closed upper
tails `t ≤ E i` to the events `E i ∈ U` of all upper sets `U` of `[0, ∞]`, among them the open
tails `t < E i` (`ProbabilityTheory.IsUpperPRDS.measure_inter_mul_le`). Hence PRDS is preserved
by coordinatewise nondecreasing transforms (`ProbabilityTheory.IsUpperPRDS.comp_monotone`), and
nonincreasing transforms of PRDS p-values, calibrators among them, are PRDS e-values [WR22,
Fact 1] (`ProbabilityTheory.IsPRDS.isUpperPRDS_comp_antitone`).

Under PRDS, the lemma of Blanchard and Roquain for upper tails bounds the expectation of a
coordinatewise nonincreasing data-dependent threshold `f X` on the event `f X ≤ g (X k)` by
`sup_x x * P (x ≤ g (X k))`, for every nondecreasing `g` [WR22, Lemma 1 (ii)]
(`ProbabilityTheory.IsUpperPRDS.lintegral_indicator_le_iSup_mul`). It reduces to the
two-variable lemma of Blanchard and Roquain for p-values,
`ProbabilityTheory.IsPVar.lintegral_indicator_le_inv_le_one`, applied to `c / g (X k)`, a
p-variable for every `c` above that supremum, and to `c / f X`.

## Main definitions

* `ProbabilityTheory.IsUpperPRDS E P N`: the e-values `E` are PRDS on the hypotheses `N` under
  `P`.

## Main statements

* `ProbabilityTheory.IsUpperPRDS.measure_inter_mul_le`: the condition of PRDS for the events of
  upper sets of `[0, ∞]`.
* `ProbabilityTheory.IsUpperPRDS.comp_monotone`: PRDS is preserved by coordinatewise
  nondecreasing transforms.
* `ProbabilityTheory.IsUpperPRDS.isPRDS_inv`, `ProbabilityTheory.IsPRDS.isUpperPRDS_comp_antitone`:
  [WR22, Fact 1], the inverses of PRDS e-values are PRDS p-values, and nonincreasing transforms of
  PRDS p-values are PRDS e-values.
* `ProbabilityTheory.isUpperPRDS_of_monotone`: nondecreasing functions of one statistic are PRDS.
* `ProbabilityTheory.IsUpperPRDS.lintegral_indicator_le_iSup_mul`: [WR22, Lemma 1 (ii)], the
  lemma of Blanchard and Roquain for upper tails.

## References

* [BR08] G. Blanchard and É. Roquain, *Two simple sufficient conditions for FDR control*,
  Electron. J. Stat. 2 (2008).
* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Positive regression dependence of e-values** [WR22, §3]: for every `i ∈ N` and every
measurable lower set `D` of vectors of e-values, `P (E ∈ D ∣ t ≤ E i)` is nonincreasing in `t`,
in the cross-multiplied form `P (E ∈ D, t ≤ E i) * P (s ≤ E i) ≤ P (E ∈ D, s ≤ E i) * P (t ≤ E i)`
for `s ≤ t`. -/
def IsUpperPRDS (E : ι → Ω → ℝ≥0∞) (P : Measure Ω) (N : Set ι) : Prop :=
  ∀ i ∈ N, ∀ D : Set (ι → ℝ≥0∞), MeasurableSet D → IsLowerSet D → ∀ ⦃s t : ℝ≥0∞⦄, s ≤ t →
    P ({ω | (E · ω) ∈ D} ∩ {ω | t ≤ E i ω}) * P {ω | s ≤ E i ω} ≤
      P ({ω | (E · ω) ∈ D} ∩ {ω | s ≤ E i ω}) * P {ω | t ≤ E i ω}

lemma isUpperPRDS_iff {E : ι → Ω → ℝ≥0∞} {P : Measure Ω} {N : Set ι} :
    IsUpperPRDS E P N ↔
      ∀ i ∈ N, ∀ D : Set (ι → ℝ≥0∞), MeasurableSet D → IsLowerSet D → ∀ ⦃s t : ℝ≥0∞⦄, s ≤ t →
        P ({ω | (E · ω) ∈ D} ∩ {ω | t ≤ E i ω}) * P {ω | s ≤ E i ω} ≤
          P ({ω | (E · ω) ∈ D} ∩ {ω | s ≤ E i ω}) * P {ω | t ≤ E i ω} :=
  Iff.rfl

variable {E p : ι → Ω → ℝ≥0∞} {P : Measure Ω} {N : Set ι} {i : ι}

/-- PRDS on a set of hypotheses passes to its subsets. -/
lemma IsUpperPRDS.mono {N' : Set ι} (h : IsUpperPRDS E P N) (hN : N' ⊆ N) :
    IsUpperPRDS E P N' :=
  fun i hi ↦ h i (hN hi)

/-- Every family of e-values is PRDS on the empty set of hypotheses. -/
@[simp]
lemma isUpperPRDS_empty : IsUpperPRDS E P ∅ :=
  fun _ hi ↦ absurd hi (Set.notMem_empty _)

/-- The measure of the event `A ∩ {Y ∈ U}`, for an upper set `U` of `[0, ∞]`, is at most the
supremum of the measures of the events `A ∩ {t ≤ Y}`, `t ∈ U`: by continuity from below, along a
sequence of `U` that decreases to its infimum. -/
private lemma measure_inter_mem_le_iSup (A : Set Ω) {Y : Ω → ℝ≥0∞} {U : Set ℝ≥0∞}
    (hU : IsUpperSet U) :
    P (A ∩ {ω | Y ω ∈ U}) ≤ ⨆ t ∈ U, P (A ∩ {ω | t ≤ Y ω}) := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hInf : sInf U ∈ U
  · refine le_iSup₂_of_le (sInf U) hInf (measure_mono (Set.inter_subset_inter_right _ ?_))
    exact fun ω (hω : Y ω ∈ U) ↦ sInf_le hω
  -- `U` is the open tail above its infimum, the union of the closed tails of a sequence of `U`.
  obtain ⟨u, hu_anti, -, hu_lim, hu_mem⟩ := (isGLB_sInf U).exists_seq_antitone_tendsto hne
  have hsub : A ∩ {ω | Y ω ∈ U} ⊆ ⋃ n, A ∩ {ω | u n ≤ Y ω} := by
    rintro ω ⟨hA, hY⟩
    have hlt : sInf U < Y ω := lt_of_le_of_ne (sInf_le hY) fun h ↦ hInf (h ▸ hY)
    obtain ⟨n, hn⟩ := (hu_lim.eventually_lt_const hlt).exists
    exact Set.mem_iUnion.2 ⟨n, hA, hn.le⟩
  calc P (A ∩ {ω | Y ω ∈ U}) ≤ P (⋃ n, A ∩ {ω | u n ≤ Y ω}) := measure_mono hsub
    _ = ⨆ n, P (A ∩ {ω | u n ≤ Y ω}) :=
        Monotone.measure_iUnion fun m n hmn ↦
          Set.inter_subset_inter_right _ fun ω (h : u m ≤ Y ω) ↦ (hu_anti hmn).trans h
    _ ≤ ⨆ t ∈ U, P (A ∩ {ω | t ≤ Y ω}) := iSup_le fun n ↦ le_iSup₂_of_le (u n) (hu_mem n) le_rfl

/-- **PRDS for upper sets**: if the e-values `E` are PRDS on `N`, the condition of PRDS holds for
the events `E i ∈ U` and `E i ∈ U'` of any upper sets `U ⊆ U'` of `[0, ∞]`, not only for the
closed upper tails `t ≤ E i`, under every measure. -/
lemma IsUpperPRDS.measure_inter_mul_le (h : IsUpperPRDS E P N) (hi : i ∈ N)
    {D : Set (ι → ℝ≥0∞)} (hD : MeasurableSet D) (hDl : IsLowerSet D) {U U' : Set ℝ≥0∞}
    (hU : IsUpperSet U) (hU' : IsUpperSet U') (hUU' : U ⊆ U') :
    P ({ω | (E · ω) ∈ D} ∩ {ω | E i ω ∈ U}) * P {ω | E i ω ∈ U'} ≤
      P ({ω | (E · ω) ∈ D} ∩ {ω | E i ω ∈ U'}) * P {ω | E i ω ∈ U} := by
  set A := {ω | (E · ω) ∈ D}
  have hG := measure_inter_mem_le_iSup (P := P) Set.univ (Y := E i) hU'
  simp only [Set.univ_inter] at hG
  calc P (A ∩ {ω | E i ω ∈ U}) * P {ω | E i ω ∈ U'}
      ≤ (⨆ t ∈ U, P (A ∩ {ω | t ≤ E i ω})) * ⨆ s ∈ U', P {ω | s ≤ E i ω} := by
        gcongr
        exact measure_inter_mem_le_iSup A hU
    _ = ⨆ t ∈ U, ⨆ s ∈ U', P (A ∩ {ω | t ≤ E i ω}) * P {ω | s ≤ E i ω} := by
        simp_rw [ENNReal.iSup_mul, ENNReal.mul_iSup]
    _ ≤ P (A ∩ {ω | E i ω ∈ U'}) * P {ω | E i ω ∈ U} := by
        refine iSup₂_le fun t ht ↦ iSup₂_le fun s hs ↦ ?_
        rcases le_total s t with hst | hts
        · calc P (A ∩ {ω | t ≤ E i ω}) * P {ω | s ≤ E i ω}
              ≤ P (A ∩ {ω | s ≤ E i ω}) * P {ω | t ≤ E i ω} := h i hi D hD hDl hst
            _ ≤ P (A ∩ {ω | E i ω ∈ U'}) * P {ω | E i ω ∈ U} := by
                gcongr
                · exact fun hω ↦ hU' hω hs
                · exact fun hω ↦ hU hω ht
        · calc P (A ∩ {ω | t ≤ E i ω}) * P {ω | s ≤ E i ω}
              ≤ P (A ∩ {ω | t ≤ E i ω}) * P {ω | t ≤ E i ω} := by gcongr
            _ ≤ P (A ∩ {ω | E i ω ∈ U'}) * P {ω | E i ω ∈ U} := by
                gcongr
                · exact fun hω ↦ hU' hω (hUU' ht)
                · exact fun hω ↦ hU hω ht

/-- **PRDS is preserved by nondecreasing transforms** [WR22, §3]: if the e-values `E` are PRDS
on `N` and each `φ k` is nondecreasing, the e-values `φ k (E k)` are PRDS on `N`, under every
measure. -/
lemma IsUpperPRDS.comp_monotone (h : IsUpperPRDS E P N) {φ : ι → ℝ≥0∞ → ℝ≥0∞}
    (hφ : ∀ k, Monotone (φ k)) : IsUpperPRDS (fun k ω ↦ φ k (E k ω)) P N := by
  intro i hi D hD hDl s t hst
  have hm : Measurable fun x : ι → ℝ≥0∞ ↦ fun k ↦ φ k (x k) :=
    measurable_pi_iff.2 fun k ↦ (hφ k).measurable.comp (measurable_pi_apply k)
  exact h.measure_inter_mul_le hi (hm hD) (hDl.preimage fun x y hxy k ↦ hφ k (hxy k))
    (U := {y | t ≤ φ i y}) (U' := {y | s ≤ φ i y}) (fun _ _ hxy h ↦ h.trans (hφ i hxy))
    (fun _ _ hxy h ↦ h.trans (hφ i hxy)) fun _ h ↦ hst.trans h

/-- **Inverted PRDS e-values are PRDS p-values** [WR22, Fact 1]: if the e-values `E` are PRDS on
`N`, the p-values `1 / E k` are PRDS on `N`, under every measure. -/
lemma IsUpperPRDS.isPRDS_inv (h : IsUpperPRDS E P N) : IsPRDS (fun k ω ↦ (E k ω)⁻¹) P N := by
  rw [isPRDS_iff]
  intro i hi D hD hDup s t hst
  have hlow : IsLowerSet {e : ι → ℝ≥0∞ | (fun k ↦ (e k)⁻¹) ∈ D} := fun e e' he' he ↦
    hDup (fun k ↦ ENNReal.inv_le_inv.2 (he' k)) he
  have hmeas : MeasurableSet {e : ι → ℝ≥0∞ | (fun k ↦ (e k)⁻¹) ∈ D} :=
    (show Measurable fun e : ι → ℝ≥0∞ ↦ fun k ↦ (e k)⁻¹ by fun_prop) hD
  have hset (u : ℝ≥0∞) : {ω | (E i ω)⁻¹ ≤ u} = {ω | u⁻¹ ≤ E i ω} := by
    ext ω; simp [ENNReal.inv_le_iff_inv_le]
  have := h i hi _ hmeas hlow (ENNReal.inv_le_inv.2 hst)
  simpa only [hset, Set.mem_ofPred_eq] using this

/-- **Inverted PRDS p-values are PRDS e-values**: if the p-values `p` are PRDS on `N`, the
e-values `1 / p k` are PRDS on `N`, under every measure. -/
lemma IsPRDS.isUpperPRDS_inv (h : IsPRDS p P N) : IsUpperPRDS (fun k ω ↦ (p k ω)⁻¹) P N := by
  intro i hi D hD hDl s t hst
  have hup : IsUpperSet {x : ι → ℝ≥0∞ | (fun k ↦ (x k)⁻¹) ∈ D} := fun x x' hx' hx ↦
    hDl (fun k ↦ ENNReal.inv_le_inv.2 (hx' k)) hx
  have hmeas : MeasurableSet {x : ι → ℝ≥0∞ | (fun k ↦ (x k)⁻¹) ∈ D} :=
    (show Measurable fun x : ι → ℝ≥0∞ ↦ fun k ↦ (x k)⁻¹ by fun_prop) hD
  have hset (u : ℝ≥0∞) : {ω | u ≤ (p i ω)⁻¹} = {ω | p i ω ≤ u⁻¹} := by
    ext ω; simp [ENNReal.le_inv_iff_le_inv]
  have := isPRDS_iff.1 h i hi _ hmeas hup (ENNReal.inv_le_inv.2 hst)
  simpa only [hset, Set.mem_ofPred_eq] using this

/-- **PRDS e-values are inverted PRDS p-values** [WR22, Fact 1]: the e-values `1 / p k` are PRDS
on `N` exactly when the p-values `p` are, under every measure. -/
lemma isUpperPRDS_inv_iff : IsUpperPRDS (fun k ω ↦ (p k ω)⁻¹) P N ↔ IsPRDS p P N :=
  ⟨fun h ↦ by simpa using h.isPRDS_inv, IsPRDS.isUpperPRDS_inv⟩

/-- **Calibrated PRDS p-values are PRDS e-values** [WR22, Fact 1]: if the p-values `p` are PRDS on
`N` and each `f k` is nonincreasing, the e-values `f k (p k)` are PRDS on `N`, under every
measure. Calibrators are nonincreasing. -/
lemma IsPRDS.isUpperPRDS_comp_antitone (h : IsPRDS p P N) {f : ι → ℝ≥0∞ → ℝ≥0∞}
    (hf : ∀ k, Antitone (f k)) : IsUpperPRDS (fun k ω ↦ f k (p k ω)) P N := by
  simpa using h.isUpperPRDS_inv.comp_monotone (φ := fun k x ↦ f k x⁻¹)
    fun k _ _ hxy ↦ hf k (ENNReal.inv_le_inv.2 hxy)

/-- **Nondecreasing functions of one statistic are PRDS**: e-values `E j = g j ∘ X` that are all
nondecreasing functions of one statistic `X` with values in a linear order are PRDS on every set
`N` of hypotheses whose e-values are measurable, under every measure. -/
lemma isUpperPRDS_of_monotone {α : Type*} [LinearOrder α] {X : Ω → α} {g : ι → α → ℝ≥0∞}
    (hg : ∀ j, Monotone (g j)) (hm : ∀ i ∈ N, Measurable fun ω ↦ g i (X ω)) :
    IsUpperPRDS (fun j ω ↦ g j (X ω)) P N := by
  have : IsPRDS (fun j ω ↦ (g j (OrderDual.ofDual (OrderDual.toDual (X ω))))⁻¹) P N :=
    isPRDS_of_monotone (X := fun ω ↦ OrderDual.toDual (X ω))
      (g := fun j a ↦ (g j (OrderDual.ofDual a))⁻¹)
      (fun j _ _ hab ↦ ENNReal.inv_le_inv.2 (hg j hab)) fun i hi ↦ (hm i hi).inv
  simpa using this.isUpperPRDS_inv

/-- **The lemma of Blanchard and Roquain for upper tails** [WR22, Lemma 1 (ii)]: if the variables
`X` are PRDS on a set `N` containing `k`, then for every measurable coordinatewise nonincreasing
threshold `f` and every nondecreasing `g`, `𝔼[f X * 𝟙{f X ≤ g (X k)}] ≤ sup_x x * P (x ≤ g (X k))`,
under every measure. [WR22, Lemma 1 (ii)] takes for `g` the rounding down to the range of `f`;
`g = id` gives the bound `sup_x x * P (x ≤ X k)`, at most `𝔼[X k]` by Markov's inequality. -/
lemma IsUpperPRDS.lintegral_indicator_le_iSup_mul {X : ι → Ω → ℝ≥0∞} {k : ι}
    (h : IsUpperPRDS X P N) (hk : k ∈ N) (hX : ∀ j, Measurable (X j))
    {f : (ι → ℝ≥0∞) → ℝ≥0∞} (hf : Antitone f) (hfm : Measurable f) {g : ℝ≥0∞ → ℝ≥0∞}
    (hg : Monotone g) :
    ∫⁻ ω, {ω | f (X · ω) ≤ g (X k ω)}.indicator (fun ω ↦ f (X · ω)) ω ∂P ≤
      ⨆ x, x * P {ω | x ≤ g (X k ω)} := by
  -- It suffices to prove the bound `c` for every finite `c ≠ 0` above the supremum.
  suffices H : ∀ c, (⨆ x, x * P {ω | x ≤ g (X k ω)}) ≤ c → c ≠ 0 → c ≠ ∞ →
      ∫⁻ ω, {ω | f (X · ω) ≤ g (X k ω)}.indicator (fun ω ↦ f (X · ω)) ω ∂P ≤ c by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hc ↦ H _ le_self_add ?_
      (ENNReal.add_ne_top.2 ⟨hc.ne, ENNReal.coe_ne_top⟩)
    exact (lt_of_lt_of_le (ENNReal.coe_pos.2 hε) le_add_self).ne'
  intro c hc hc0 hctop
  have hY : Measurable fun ω ↦ g (X k ω) := hg.measurable.comp (hX k)
  have hfX : Measurable fun ω ↦ f (X · ω) := hfm.comp (measurable_pi_iff.2 hX)
  -- The events `c / y ≤ s` are the events `c / s ≤ y`.
  have hdiv (y s : ℝ≥0∞) : c / y ≤ s ↔ c / s ≤ y := by
    rw [div_eq_mul_inv, mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop),
      ENNReal.inv_le_iff_inv_le, ENNReal.inv_div (Or.inl hctop) (Or.inl hc0)]
  have hiff (y z : ℝ≥0∞) : c / y ≤ c / z ↔ z ≤ y := by
    rw [hdiv, ENNReal.div_div_cancel hc0 hctop]
  -- `c / g (X k)` is a p-variable, since `x * P (x ≤ g (X k)) ≤ c` for every `x`.
  have hU : IsPVar (fun ω ↦ c / g (X k ω)) {P} := by
    refine isPVar_singleton_iff.2 ⟨hY.const_div c, fun s ↦ ?_⟩
    simp_rw [hdiv]
    have hx : c / s * P {ω | c / s ≤ g (X k ω)} ≤ c :=
      (le_iSup (fun x ↦ x * P {ω | x ≤ g (X k ω)}) (c / s)).trans hc
    calc P {ω | c / s ≤ g (X k ω)} ≤ c / (c / s) :=
          (ENNReal.le_div_iff_mul_le (Or.inr hc0) (Or.inr hctop)).2 (by rwa [mul_comm])
      _ = s := ENNReal.div_div_cancel hc0 hctop
  -- `c / f X` depends positively on it, by PRDS for the upper sets `{y | c / s ≤ g y}`.
  have key := hU.lintegral_indicator_le_inv_le_one (V := fun ω ↦ c / f (X · ω))
    (hfX.const_div c) fun t s s' hss' ↦ by
      simp_rw [hdiv]
      exact h.measure_inter_mul_le hk (D := {x | c / t ≤ f x})
        (measurableSet_le measurable_const hfm) (fun x y hxy hy ↦ hy.trans (hf hxy))
        (U := {y | c / s ≤ g y}) (U' := {y | c / s' ≤ g y})
        (fun a b hab ha ↦ ha.trans (hg hab)) (fun a b hab ha ↦ ha.trans (hg hab))
        fun y hy ↦ (ENNReal.div_le_div_left hss' c).trans hy
  -- And `𝟙{c / g (X k) ≤ c / f X} / (c / f X) = 𝟙{f X ≤ g (X k)} * f X / c`.
  calc ∫⁻ ω, {ω | f (X · ω) ≤ g (X k ω)}.indicator (fun ω ↦ f (X · ω)) ω ∂P
      = ∫⁻ ω, c * {ω | c / g (X k ω) ≤ c / f (X · ω)}.indicator
          (fun ω ↦ (c / f (X · ω))⁻¹) ω ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : f (X · ω) ≤ g (X k ω)
        · rw [Set.indicator_of_mem (s := {ω | f (X · ω) ≤ g (X k ω)}) hω,
            Set.indicator_of_mem (s := {ω | c / g (X k ω) ≤ c / f (X · ω)}) ((hiff _ _).2 hω),
            ENNReal.inv_div (Or.inr hctop) (Or.inr hc0), ENNReal.mul_div_cancel hc0 hctop]
        · rw [Set.indicator_of_notMem (s := {ω | f (X · ω) ≤ g (X k ω)}) hω,
            Set.indicator_of_notMem (s := {ω | c / g (X k ω) ≤ c / f (X · ω)})
              (mt (hiff _ _).1 hω), mul_zero]
    _ = c * ∫⁻ ω, {ω | c / g (X k ω) ≤ c / f (X · ω)}.indicator
          (fun ω ↦ (c / f (X · ω))⁻¹) ω ∂P := lintegral_const_mul' _ _ hctop
    _ ≤ c * 1 := by gcongr
    _ = c := mul_one c

end ProbabilityTheory
