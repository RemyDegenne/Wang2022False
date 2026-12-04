# Unused hypotheses of frozen headline statements

Several headline statements carry hypotheses that their proofs do not need (`0 < α`, `α < 1`, the
measurability of the p-values of the false nulls, `[IsProbabilityMeasure P]`), while the comparator
challenges freeze the statements. Decided in the round of 2026-12-04 (arbitrary dependence), for
the rounds that prove the remaining ones:

- **Keep the elaborated statement.** The binders stay in the same order and with the same kinds as
  in the challenge; only the source text changes.
- **An unused section instance** (`[IsProbabilityMeasure P]` in a `variable` line) triggers the
  `unusedSectionVars` linter, and `omit … in` would drop it from the statement. Move the binders
  of the `variable` line into the signature of the theorem, in the same order
  (`theorem theorem_3 [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {E …}` after
  `variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}`), and mark the theorem
  `@[nolint unusedArguments]` for Mathlib's `unusedArguments` linter.
- **An unused named hypothesis** takes a `_` prefix (`_hα0`), the standard idiom; `clear` does not
  silence the `unusedVariables` linter. `lake comparator` compares the challenge and solution
  `ConstantVal`s with their derived `BEq`, so the types with `Expr ==`, which is `Expr.eqv`: alpha
  equivalence, blind to binder names (checked: two `forallE` differing only in the binder name are
  `==` but not `Expr.equal`).
- **Say so in the docstring**: "The proof does not use `0 < α`, `α < 1` and that `P` is a
  probability measure."
- **Check** with `set_option pp.all true` and `#check @Wang2022False.<name>` in a scratch file
  importing `Challenge_<name>` (after `lake build Comparator`), and in one importing `Solution`:
  the outputs agree up to the `_` of binder names.
