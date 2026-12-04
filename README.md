# Wang2022False

A Lean 4 formalization of *False discovery rate control with e-values* (Ruodu Wang and Aaditya
Ramdas, J. R. Stat. Soc. Ser. B 84, 2022, arXiv:2009.02824), main text, on top of
[LMLExplore](https://github.com/LeanMachineLearning/LMLExplore), and so of
[LML](https://github.com/LeanMachineLearning/LML), [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
and [Mathlib](https://github.com/leanprover-community/mathlib4). Made from
[lml-paper-template](https://github.com/LeanMachineLearning/lml-paper-template).

- Website: https://RemyDegenne.github.io/Wang2022False/, with the blueprint, the referee site and the
  literature links (which declarations formalize which results of the paper). CI builds it on each
  push to `main`. `scripts/formalize.sh` also commits the literature links, as
  `literature/annotations.jsonl`, when the paper is formalized and after the final bump.
- The paper: `source/`. Errors found in it, with their corrections: `notes/paper-errata.md`.
- The paper's results: `Wang2022False/WR2022/`, one file per result, listed with their status in
  `formalization.yaml`; comparator challenges in `comparator/`.
- Library-shaped material: `Wang2022False/ForLMLExplore/`, which Tau Ceti workers port to LMLExplore;
  `PAPER_ROADMAP.md` says where each item goes.

## Status

Phase 1 is done (2026-12-04): 31 headline statements of the main text, with comparator challenges,
checked against the paper by the formalizing agent (no human yet). 10 are proved, from LMLExplore's
e-BH and PRDS libraries or directly; 21 are left to phase 2. Phase 2 has proved PRDS for e-values
(Fact 1, Lemma 1), the results under arbitrary dependence (Proposition 1, Theorems 1–3,
Proposition 4, Theorem 5), BH under independence (the equality of Theorem 1, Proposition 5),
e-BH under PRDS (Theorem 4, Theorem 2 and Proposition 4 under PRDS), Proposition 3 and Examples
2–6: all 31 headline results are proved. Three errors of the paper are in
`notes/paper-errata.md`: the equality case of Theorem 1 needs the null p-values independent of the
others (E1), the formulas of Examples 2 and 5 need `α b λ ≤ 1` (E2), and Theorem 4 needs the PRDS
of the e-values fed to e-BH (E3).

## Building

```bash
scripts/build.sh
```

The script fetches Mathlib's and Tau Ceti's prebuilt files, then runs `lake build`; its arguments go
to `lake build`.

## Working on it

The workflow is the `formalize-paper` skill of the `lml` Claude Code plugin
([lml-claude](https://github.com/LeanMachineLearning/lml-claude)). Phase 1 (outline, blueprint,
statements) is done in a Claude Code session. After it, `scripts/formalize.sh`, in a terminal or
tmux, proves the rest and sends the reusable parts to LMLExplore, with one agent or, as the end of
phase 1 chose (`--agents N` changes it), several agents on independent areas of the blueprint, each
in its own worktree under `.tauceti/slots/`. `scripts/formalize.sh ui` follows it in the browser,
during a run or after it: the rounds and their slots, the commits, the pull requests to LMLExplore,
the Tau Ceti workers and the costs, on one timeline.
