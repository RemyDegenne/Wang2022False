# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)),
that this repository proves the headline results claimed in [`formalization.yaml`](../formalization.yaml)
without having to read or trust the Lean development in `Wang2022False/`.

**Status.** 31 challenges, generated at the end of phase 1 (2026-12-04). 28 are proved, those with
status `proved` in `formalization.yaml`; 3 are left: `theorem_2_prds`, `theorem_4` and
`proposition_4_prds`. `scripts/comparator-verify.sh proposition_2`
passed, sandboxed, on 2026-12-04, and `scripts/comparator-verify.sh --insecure` on `example_2` to
`example_6` on the same day, from a round's worktree, where the sandbox cannot resolve the shared
packages; the full run waits for the end of phase 2.

Each challenge is one file that imports modules of LMLExplore, LML, Tau Ceti and Mathlib only (those
the project uses), no project modules and no sibling helpers.

## The trust story

For each headline theorem `Wang2022False.<name>` there is a challenge file `Challenge_<name>.lean` and a
config `<name>.json`; the list is `targets.txt`:

| paper result | challenge(s) |
|---|---|
| Theorem 1 (BH and BY: arbitrary dependence, PRDS, corrected equality E1) | `theorem_1`, `theorem_1_prds`, `theorem_1_eq` |
| Fact 1 (PRDS of calibrated p-values and of inverted e-values) | `fact_1_calibrator`, `fact_1_inv` |
| Proposition 1 (the threshold `t_α` of e-BH) | `proposition_1` |
| Theorem 2 (FDR of e-BH with boosting: arbitrary dependence, raw e-values, PRDS) | `theorem_2`, `theorem_2_raw`, `theorem_2_prds` |
| Proposition 2 (FDR of self-consistent procedures) | `proposition_2` |
| §5.1–5.2 (post-selection, weighted and approximate e-BH) | `section_5_1_postSelection`, `section_5_2_weighted`, `section_5_2_approximate` |
| Lemma 1 (i)–(iii) | `lemma_1_i`, `lemma_1_ii`, `lemma_1_iii` |
| Theorem 3 (FDR of e-BH under arbitrary dependence, `y_α ≤ α`) | `theorem_3`, `theorem_3_raw` |
| Examples 2–4 (boosting calibrated e-values and likelihood ratios, sharpness) | `example_2`, `example_2_half`, `example_3`, `example_4` |
| Theorem 4 (FDR of e-BH under PRDS, corrected E3, `z_α ≤ α`) | `theorem_4`, `theorem_4_raw` |
| Proposition 3 (the best boosting factor under PRDS) | `proposition_3` |
| Examples 5–6 (boosting under PRDS) | `example_5`, `example_6` |
| Theorem 5 (optimality of e-BH) | `theorem_5` |
| Proposition 4 (`𝒟(ψ)` under arbitrary dependence and PRDS) | `proposition_4`, `proposition_4_prds` |
| Proposition 5 (weak optimality of BH) | `proposition_5` |

Each challenge states the theorem with `sorry`, with every definition of the project that the
statement rests on copied verbatim from its source by
[challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the definitions of
LMLExplore, LML, Tau Ceti and Mathlib that it uses are imported. A reader checks the *statement*
(the challenge file) by hand and lets comparator check that the project proves exactly it, with
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the proofs replayed through the
kernel. The config also lists the lemmas the definitions use, left `sorry` in the challenge and
proved by the project, and the theorems Lean makes of the proofs inside definitions.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements).
