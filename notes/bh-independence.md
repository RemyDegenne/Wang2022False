# BH under independence: design decisions (phase 2)

Area `chap:bh-independence` with `chap:prereq-bh` (items R10, R16), round of 2026-12-04.

## The lemmas of `ForLMLExplore/EValues/MultipleTesting/LeaveOneOut.lean`

- **Leave-one-out in terms of e-values.** BH is LMLExplore's e-BH applied to `p⁻¹`, so the
  leave-one-out lemma is stated for e-BH, with the e-value of `i` raised to `∞`
  (`Function.update e i ∞`) in place of the p-value set to `0`. Its core is that e-BH does not
  depend on the e-value of a hypothesis it rejects (`eBH_eq_of_mem_of_mem`), from the
  characterization of e-BH as the largest self-consistent set; it needs a level `α ≠ 0`, for which
  a hypothesis with e-value `∞` is always rejected.
- **Independence of one null from the others.** The hypothesis is
  `IndepFun (p i) (fun ω (j : {j // j ≠ i}) ↦ p j ω) P`, as in the frozen statement of Theorem 1
  (equality): weaker than the mutual independence of all p-values of [BH95]. The number `R⁰` of
  rejections once `p i` is set to `0` is written as a measurable function of the other p-values,
  so independence factorizes `P (K ≤ α r / p i, R⁰ = r)` directly
  (`IndepFun.measure_inter_preimage_eq_mul`), with no product measure or conditional expectation.
- **Both directions of S2.** The bound `≤ α * K₀ / K` for null p-values that are p-variables
  (`lintegral_fdp_eBH_inv_le_of_indepFun`) comes for free from the same formula, under
  `IsZeroOrProbabilityMeasure`; the equality for uniform nulls
  (`lintegral_fdp_eBH_inv_eq_of_indepFun`) holds for every level `α ≤ 1` and needs no instance on
  `P`, since the uniformity of one null p-value makes it a probability measure. Both state the
  bound as `α * #N / K`, as LMLExplore's `IsPRDS.lintegral_fdp_eBH_inv_le` does.
- **Citations.** [BH95, Theorem 1] for the bound and [WR22, Theorem 1] for the equality (in its
  corrected form, erratum E1). [BH95] was added to `literature/bibliography.json` and to the
  blueprint's bibliography. The leave-one-out lemma itself carries no numbered citation.

## Proposition 5

- **The configuration** of the first claim is identical uniform p-values on `unitInterval` (a
  `Type` with a probability `volume`, as `hFDR` quantifies over `Ω' : Type`), all of true nulls.
  They are PRDS by LMLExplore's `isPRDS_of_monotone` (nondecreasing functions of one statistic).
  The proof only uses `P (U ≤ x) = x` for the `x ∈ [0, 1]` with `1 ≤ ψ x`, and takes the supremum
  of these `x`, so it never needs the continuity of `ψ` to identify `ψ⁻¹ 1`.
- **The inclusion** is a self-consistency argument: the rejection set of `𝒟(ψ)` is self-consistent
  for BH at level `α`, by [WR22, (29)] and the first claim.

## Frozen statements with unused hypotheses

`theorem_1_eq` (`0 < α`, the probability measure) and `proposition_5` (`α < 1`, the continuity of
`ψ` and `ψ 0 = ∞`, through `IsDecreasingTransform`) carry hypotheses that their proofs do not use.
As in `notes/prds-e-values.md`, the hypotheses stay, the docstrings say which ones the proofs do not
use, and the declarations silence the unused-variable linters and Mathlib's `unusedArguments`
linter.
