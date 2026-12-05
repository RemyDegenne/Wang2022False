# Paper roadmap: False discovery rate control with e-values

Paper: RemyDegenne/Wang2022False · LMLExplore 7e956c406b0c · LMLRoadmaps b204221bb3c4 · Refreshed 2026-12-05

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | e-BH, self-consistency and the FDR of self-consistent procedures | exists | `ProbabilityTheory.lintegral_fdp_le_of_isSelfConsistent` | – | |
| R2 | The threshold form of e-BH and the number of rejections | exists | `ProbabilityTheory.mem_eBH_iff_le_mul_card` | – | |
| R3 | PRDS of p-values, the lemma of Blanchard and Roquain and BH under PRDS | exists | `ProbabilityTheory.IsPRDS.lintegral_fdp_eBH_inv_le` | – | |
| R4 | p-variables and p-to-e calibrators | exists | `ProbabilityTheory.IsPToECalibrator` | – | |
| R5 | The truncation `T` to the grid of e-BH, its layer-cake formula, the threshold `t_α` and the FDR of e-BH under arbitrary dependence with boosting | target | EValues 8.2 | PR #779 | `ForLMLExplore/EValues/MultipleTesting/Truncation.lean`, `ForLMLExplore/EValues/MultipleTesting/Threshold.lean` |
| R6 | The BY bound: BH at level `α` has FDR at most `ℓ_K K₀ α / K` under arbitrary dependence, and e-BH applied to transformed p-values | target | EValues 8.2 | proved | `ForLMLExplore/EValues/MultipleTesting/BenjaminiYekutieli.lean`, `WR2022/Theorem1.lean`, `WR2022/Proposition4.lean` |
| R7 | Post-selection e-BH | target | EValues 8.2 | merged #778 | `WR2022/Section5.lean` |
| R8 | PRDS of e-values: definition, invariance under monotone transforms, equivalence with PRDS of p-values, the lemma of Blanchard and Roquain for upper tails | target | EValues 8.5 | proved | `ForLMLExplore/EValues/MultipleTesting/UpperPRDS.lean`, `WR2022/Fact1.lean` |
| R9 | The technical lemma for data-dependent thresholds under independence and arbitrary dependence | target | EValues 8.5 | proved | `WR2022/Lemma1.lean` |
| R10 | The FDR of BH equals `K₀ α / K` when each null p-value is uniform and independent of the others | target | EValues 8.5 | proved | `ForLMLExplore/EValues/MultipleTesting/LeaveOneOut.lean`, `WR2022/Theorem1Eq.lean` |
| R11 | Optimality of e-BH among increasing transforms | target | EValues 8.5 | proved | `ForLMLExplore/EValues/MultipleTesting/EClosure.lean`, `WR2022/Theorem5.lean` |
| R12 | Weighted and approximate e-BH | paper | | proved | `WR2022/Section5.lean` |
| R13 | The best boosting factor of a continuous e-value under PRDS | paper | | proved | `WR2022/Proposition3.lean` |
| R14 | The examples: boosting calibrated e-values and Gaussian likelihood ratios, sharpness of the FDR bound | paper | | proved | `WR2022/Example2.lean`, `WR2022/Example3.lean`, `WR2022/Example4.lean`, `WR2022/Example5.lean`, `WR2022/Example6.lean` |
| R15 | The FDR of e-BH under PRDS, with boosting, and of `𝒟(ψ)` for PRDS p-values | target | EValues 8.5 | proved | `ForLMLExplore/EValues/MultipleTesting/UpperPRDSFDR.lean`, `WR2022/Theorem4.lean`, `WR2022/Theorem2Prds.lean`, `WR2022/Proposition4Prds.lean` |
| R16 | Optimality of BH among decreasing transforms of PRDS p-values | target | EValues 8.5 | proved | `WR2022/Proposition5.lean` |
| R17 | The law of a uniform p-value, the attained left quantiles of `ℝ≥0∞`-valued variables and the tails of the power calibrators | target | EValues 0.1 | proved | `ForLMLExplore/EValues/PVariable.lean`, `ForLMLExplore/EValues/Calibrator.lean` |

## Notes

- R5: EValues 8.2 asks for "the Benjamini–Hochberg–Yekutieli procedure as e-BH applied to the
  calibrated p-variables `T (α / (ℓ_K * p i)) / α` [RW, Proposition 9.16]", which needs the
  truncation `T` and the boosting bound `𝔼[FDP] ≤ K⁻¹ ∑_{k ∈ N} 𝔼[T (α E'_k)]` [WR22, Theorem 3].
  The port states them for any level `α ∉ {0, ∞}`, with `T` for any number `K` of hypotheses, in
  `LMLExplore/EValues/MultipleTesting/`, beside `EBH.lean`; the threshold `t_α` is
  `K / (α * max #(eBH e α) 1)`, so it needs no separate definition there. Proved (2026-12-04):
  `Threshold.lean` has the threshold form of e-BH and the FDR formula (35) for every level
  `α ∉ {0, ∞}`, and `Truncation.lean` the API of `T`, its layer-cake formulas and the bound
  `FDR ≤ (∑_{k ∈ N} 𝔼[T (α E k)]) / K` for every level.
- R6: the BY bound follows from R5 with `E' k = 1 / p k`; the port names it as EValues 8.2 does,
  through calibrated p-variables, and keeps `ℓ_K = ∑_{j ≤ K} 1 / j` as a sum. Proved
  (2026-12-04): `BenjaminiYekutieli.lean` has `𝔼[T (α / p)] ≤ α ℓ_K` for a p-variable and the
  bound for every level; Proposition 4 is the same argument for `ψ (p k)` at level `1`, with the
  paper's `ψ⁻¹`, and stays in the paper.
- R11: `EClosure.lean` holds `fdp_eq_one`, a nonempty rejection set of true nulls has false
  discovery proportion `1`, which belongs beside LMLExplore's `fdp`. EValues 8.5, its bullet
  "Optimality of step-up procedures", asks for [WR22, Theorem 5] and, with R16, Proposition 5; the
  port moves `WR2022/Theorem5.lean` beside LMLExplore's `EBH.lean`.
- R7: [WR22, §5.1] is cited by EValues 8.2; the proof is the self-consistency of the rejection set
  for all `K` hypotheses, so the port is a short lemma beside
  `lintegral_fdp_le_of_isSelfConsistent`. PR #778 (merged 2026-12-04) ports it through weighted
  e-BH; it leaves out the weighted and approximate e-BH of the same file, which are R12.
- R8: `ProbabilityTheory.IsUpperPRDS` mirrors LMLExplore's `IsPRDS` (cross-multiplied, measurable
  lower sets, upper tails). The lemma of Blanchard and Roquain for upper tails reduces to
  LMLExplore's two-variable `IsPVar.lintegral_indicator_le_inv_le_one`. EValues 8.5, its bullet
  "PRDS of e-values", asks for the definition, its invariance under coordinatewise nondecreasing
  measurable transforms, the equivalence with the PRDS of the inverses as p-values, and [WR22, Fact
  1].
- R9: EValues 8.5, its bullet "The lemma of Blanchard and Roquain for upper tails", asks for [WR22,
  Lemma 1] with its versions under independence and under arbitrary dependence. The item's file is
  in the paper's folder; the port moves it beside `UpperPRDS.lean`.
- R10: `ForLMLExplore/EValues/MultipleTesting/LeaveOneOut.lean` holds what EValues 8.5, its bullet
  "BH under independence", asks for: the leave-one-out lemma of e-BH (raising a rejected e-value to
  `∞` leaves the rejection set unchanged), and the FDR of BH when each null p-value is independent
  of the other p-values, at most `α * K₀ / K` for p-variables and exactly `α * K₀ / K` for uniform
  ones with `α ≤ 1`, beside LMLExplore's `IsPRDS.lintegral_fdp_eBH_inv_le`.
- R8, R15 and R11, R16 are split along the areas of the blueprint, so that parallel rounds of
  `formalize.sh` claim disjoint items: R15 needs R5's threshold lemmas and R8's lemma of Blanchard
  and Roquain for upper tails.
- R15: proved (2026-12-04). `UpperPRDSFDR.lean` has
  `ProbabilityTheory.IsUpperPRDS.lintegral_fdp_eBH_le`, the FDR of e-BH applied to PRDS statistics,
  `K⁻¹ ∑_{k ∈ N} max_{1 ≤ j ≤ K} K / j * P (K / j ≤ α * E k)`, for every measure and every level
  `α ∈ [0, ∞]`, with the values of `T` on its grid and `sup_y y * P (y ≤ T Z)` as a maximum over the
  grid. A port puts them beside `UpperPRDS.lean` (and the truncation lemmas in `Truncation.lean`);
  Theorem 2 with boosting and Proposition 4 under PRDS are one-line specializations and stay in the
  paper. EValues 8.5, its bullet on the lemma of Blanchard and Roquain, asks for this bound and for
  the boosting of PRDS e-values that it gives [WR22, Theorems 2 and 4].
- R16: EValues 8.5, its bullet "Optimality of step-up procedures", asks for [WR22, Proposition 5]
  with Theorem 5 (R11). The item's file is in the paper's folder; the port moves it beside R11's.
- R17: the uniform law is stated for `U : Ω → ℝ≥0∞` with `P (U ≤ t) = min t 1`, the form of
  `IsExactPVar.measure_le_eq_min`, beside `map_ofReal_volume_restrict_Icc_Iic`; the tails of
  `powCalibrator κ` go to `EValues/Calibrator.lean`. The Gaussian computations of the examples use
  Tau Ceti's `gaussianReal_tilted_mul` and `measureReal_Ici_gaussianReal_eq_cdf`. EValues 0.1 asks
  for the uniform law and the attained left quantiles, and EValues 0.2 for the Pareto tails of the
  power calibrators.

## Proposed targets

None: every library-shaped item is tagged `exists`, `target` or `refactor`.
