/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Null.SuperUniform

/-!
# The law of an exact p-variable and the quantiles of `ℝ≥0∞`-valued variables

A random variable `U : Ω → ℝ≥0∞` with `P (U ≤ t) = min t 1` for every `t`, such as an exact
p-variable (`ProbabilityTheory.IsExactPVar.measure_le_eq_min`), has the uniform law on `[0, 1]`,
seen as a law on `ℝ≥0∞`. Integrals of functions of `U` are then Lebesgue integrals on `[0, 1]`,
as in the computations of [WR22, Examples 2 and 5].

The left `β`-quantile `inf {t | β ≤ P (E ≤ t)}` of a random variable `E : Ω → ℝ≥0∞` is attained:
`P (E ≤ q) ≥ β` at the quantile `q` itself, by the right-continuity of `t ↦ P (E ≤ t)`
[WR22, proof of Proposition 3].

## Main statements

* `ProbabilityTheory.map_eq_map_ofReal_volume_restrict_Icc`: the law of `U` is the uniform law on
  `[0, 1]`, and `ProbabilityTheory.IsExactPVar.map_eq`: so is the law of an exact p-variable.
* `ProbabilityTheory.le_measure_le_sInf`: the left `β`-quantile `q` of `E` has `β ≤ P (E ≤ q)`.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : Set (Measure Ω)}

/-- **The law of a uniform variable on `[0, 1]`**: a measurable `U : Ω → ℝ≥0∞` with
`P (U ≤ t) = min t 1` for every `t` has the uniform law on `[0, 1]`, as a law on `ℝ≥0∞`. -/
lemma map_eq_map_ofReal_volume_restrict_Icc {U : Ω → ℝ≥0∞} (hU : Measurable U)
    (hUunif : ∀ t, P {ω | U ω ≤ t} = min t 1) :
    P.map U = (volume.restrict (Icc (0 : ℝ) 1)).map ENNReal.ofReal := by
  have : IsProbabilityMeasure P := ⟨by simpa using hUunif ∞⟩
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply hU measurableSet_Iic, map_ofReal_volume_restrict_Icc_Iic]
  exact hUunif t

/-- **The law of an exact p-variable** under a probability measure of the null is the uniform law
on `[0, 1]`, as a law on `ℝ≥0∞`. -/
lemma IsExactPVar.map_eq {p : Ω → ℝ≥0∞} (hp : IsExactPVar p S) (hP : P ∈ S)
    [IsProbabilityMeasure P] :
    P.map p = (volume.restrict (Icc (0 : ℝ) 1)).map ENNReal.ofReal :=
  map_eq_map_ofReal_volume_restrict_Icc hp.measurable (hp.measure_le_eq_min hP)

/-- **The left quantile is attained**: for a measurable `E : Ω → ℝ≥0∞`, a finite measure `P` and
`β ≤ P univ`, the left `β`-quantile `q = inf {t | β ≤ P (E ≤ t)}` satisfies `β ≤ P (E ≤ q)`, by the
right-continuity of `t ↦ P (E ≤ t)`. -/
lemma le_measure_le_sInf [IsFiniteMeasure P] {E : Ω → ℝ≥0∞} (hE : Measurable E) {β : ℝ≥0∞}
    (hβ : β ≤ P univ) :
    β ≤ P {ω | E ω ≤ sInf {t | β ≤ P {ω | E ω ≤ t}}} := by
  set T := {t | β ≤ P {ω | E ω ≤ t}}
  have hT : T.Nonempty := ⟨∞, by simpa [T] using hβ⟩
  obtain ⟨u, hu, hlim, huT⟩ := exists_seq_tendsto_sInf hT (OrderBot.bddBelow T)
  have h_eq : {ω | E ω ≤ sInf T} = ⋂ n, {ω | E ω ≤ u n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h n ↦ h.trans (sInf_le (huT n)), fun h ↦ ge_of_tendsto' hlim h⟩
  rw [h_eq, Antitone.measure_iInter (fun m n hmn ω hω ↦ le_trans hω (hu hmn))
    (fun n ↦ (measurableSet_le hE measurable_const).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf huT

end ProbabilityTheory
