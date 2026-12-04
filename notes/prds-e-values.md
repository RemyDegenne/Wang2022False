# PRDS for e-values: design decisions (phase 2)

Area `chap:prds` with `chap:prereq-prds` (items R8, R9), round of 2026-12-04.

## The lemmas of `ForLMLExplore/EValues/MultipleTesting/UpperPRDS.lean`

- **Every measure.** The extension of the PRDS condition from the closed upper tails `t ≤ E i` to
  the events of all upper sets of `[0, ∞]` (`IsUpperPRDS.measure_inter_mul_le`) needs no
  finiteness: each side is bounded through `P (A ∩ {E i ∈ U}) ≤ sup_{t ∈ U} P (A ∩ {t ≤ E i})`
  (continuity from below, along a sequence of `U` decreasing to `inf U`), and each product of
  closed-tail probabilities is bounded by PRDS or by monotonicity. So all the consequences
  (`comp_monotone`, `isUpperPRDS_comp_antitone`, the lemma of Blanchard and Roquain) hold for every
  measure, and need no measurability of the e-values except where `IsPVar` asks for it.
- **The lemma of Blanchard and Roquain for upper tails** is stated for any nondecreasing `g` in
  place of the paper's rounding `X'_k`: `𝔼[f X 𝟙{f X ≤ g (X k)}] ≤ sup_x x P (x ≤ g (X k))`.
  Lemma 1 (ii) takes for `g` the rounding to the range of `f`, and Theorem 4 (`chap:prds-fdr`) can
  take `g = T (α ·) / α` directly, without going through Lemma 1 (ii) and its ℝ≥0-valued `f`.
- **Inversion** is proved in both directions (`IsUpperPRDS.isPRDS_inv`, `IsPRDS.isUpperPRDS_inv`,
  `isUpperPRDS_inv_iff`); antitone transforms of PRDS p-values are then a corollary of
  `comp_monotone`, and nondecreasing functions of one statistic (`isUpperPRDS_of_monotone`) a
  corollary of LMLExplore's `isPRDS_of_monotone` on the order dual.

## Frozen statements with unused hypotheses

`fact_1_calibrator` (measurability of the p-values, the probability measure), `lemma_1_i`
(measurability of `f`, the probability measure) and `lemma_1_ii` (the probability measure) carry
hypotheses that their proofs do not use. The statements are frozen by their comparator challenges,
so the hypotheses stay; each docstring says which ones the proof does not use, and the declaration
silences the compile-time linters (`set_option linter.unusedVariables false in`,
`set_option linter.unusedSectionVars false in`) and Mathlib's `unusedArguments` linter
(`@[nolint unusedArguments]`), with a comment. The general statements without these hypotheses are
the library lemmas of `UpperPRDS.lean`.
