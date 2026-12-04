# Errata of "False discovery rate control with e-values"

Errors found in the paper while formalizing it, with their corrections. Each entry gives where the
error is (the revision of the paper, the result, the page or equation), the error, the correction,
the declarations that state the corrected form, the kind of error and when it was found. Entries
are numbered `E1`, `E2`, … and never renumbered.

## E1. Theorem 1: the equality case needs the null p-values independent of the others

- **Where:** arXiv:2009.02824v5, Theorem 1, page 7, last sentence.
- **Error:** the theorem states that, for PRDS p-values, the bound `𝔼[F/R] ≤ K₀ α / K` of the BH
  procedure is an equality "if the null p-values are iid uniform on [0, 1]". This fails when the
  non-null p-values depend on the null ones. With `K = 2`, one null p-value `P₁` uniform and the
  non-null `P₂ = min(1, 10 P₁)`, the vector is PRDS (both coordinates are nondecreasing functions
  of `P₁`). BH at level `α ≤ 1/10` rejects both hypotheses when `P₁ ≤ α/10` and only the first
  when `α/10 < P₁ ≤ α/2`, so its false discovery rate is `α/20 + 2α/5 = 0.45 α`, not
  `K₀ α / K = 0.5 α`.
- **Correction:** the equality holds when each null p-value is uniform on `[0, 1]` and independent
  of all the other p-values (true for i.i.d. uniform null p-values independent of the non-null
  ones), with no PRDS assumption: on `{P_k ≤ α r / K}`, BH rejects `r` hypotheses exactly when it
  does after setting `P_k` to `0`, an event independent of `P_k`, so
  `𝔼[𝟙{k rejected} / R] = ∑_r (α r / K) P (R_k⁰ = r) / r = α / K` for each true null `k`.
- **Lean:** `Wang2022False.theorem_1_eq` states the corrected form.
- **Kind:** missing hypothesis.
- **Found:** phase-1 statement check, 2026-12-04.

## E2. Examples 2 and 5: the formulas need `α b λ ≤ 1`

- **Where:** arXiv:2009.02824v5, Example 2, page 14 (the formula for `ȳ_{α,k}(b)`), and Example 5,
  page 16 (the formulas for `t P(E_k ≥ t)` and `z_{α,k}(b)`).
- **Error:** for `E_k = λ P_k^{λ-1}` with `P_k` uniform, the paper gives
  `ȳ_{α,k}(b) = (λ^λ α b)^{1/(1-λ)}` and, "for `b ≥ 1`", `z_{α,k}(b) = P(α b E_k ≥ 1) =
  (λ α b)^{1/(1-λ)}`. Both computations integrate over `u ≤ (α b λ)^{1/(1-λ)}` as if this bound
  were at most `1`, that is, assume `α b λ ≤ 1`. Otherwise `α b E_k ≥ α b λ > 1` always, so that
  `ȳ_{α,k}(b) = α b` and `z_{α,k}(b) = P(α b E_k ≥ 1) = 1`. For `λ = 1/2`, `α = 0.05` and `b = 50`,
  the formulas give `ȳ = 3.125` instead of `2.5` and a probability `z = 1.5625 > 1`. Likewise
  `t P(E_k ≥ t) = (λ t^{-λ})^{1/(1-λ)}` holds for `t ≥ λ` only (for `t < λ`, `P(E_k ≥ t) = 1`).
- **Correction:** add `α b λ ≤ 1` (and `t ≥ λ`). The boosting factors the examples recommend,
  `(2/α)^{1/2}` for `λ = 1/2` in Example 2 and `(λ α^λ)^{-1}` in Example 5, satisfy it, so the
  conclusions of the examples stand.
- **Lean:** `Wang2022False.example_2` and `Wang2022False.example_5` state and prove the corrected
  forms.
- **Kind:** missing hypothesis.
- **Found:** phase-1 statement check, 2026-12-04.

## E3. Theorem 4: PRDS is needed for the e-values fed to e-BH

- **Where:** arXiv:2009.02824v5, Theorem 4, page 15.
- **Error:** the theorem assumes that "the raw e-values are PRDS" and concludes for e-BH "applied
  to arbitrary non-negative random variables `E'_1, …, E'_K`". Read literally, the conclusion
  fails, since the `E'_k` need not be related to the raw e-values: for `E'_k = 1 / P_k` with
  uniform p-values `P_k`, `z_α = α`, and e-BH applied to the `E'_k` is the BH procedure, whose
  false discovery rate exceeds `K₀ α / K` for some arbitrarily dependent p-values (the factor
  `ℓ_K` of the BY procedure "cannot be improved in general", page 7). The proof applies
  Lemma 1 (ii) to `X = E'`, so it uses the PRDS of the `E'_k`.
- **Correction:** assume that the `E'_k` are PRDS. This follows from the PRDS of the raw e-values
  when the `E'_k` are nondecreasing transforms of them, as boosted e-values are, since PRDS is
  invariant under such transforms (Remark 3).
- **Lean:** `Wang2022False.theorem_4` assumes the PRDS of the `E'_k`;
  `Wang2022False.theorem_2_prds` assumes the PRDS of the raw e-values and nondecreasing boosting
  transforms.
- **Kind:** missing hypothesis.
- **Found:** phase-1 statement check, 2026-12-04.
