# Contributing to spinelean

Thank you for your interest in spinelean. The full contributor rules are in
[`CLAUDE.md`](CLAUDE.md) (Japanese). That file is the single source of truth,
and this page only summarizes it.

## Before you open a pull request

1. Branch from `main`.
2. Run `make check`. It must end with `make check: all ok`.
3. Write one record of your change in `docs/trust-boundary/changes/`.
   See [`docs/trust-boundary/changes/README.md`](docs/trust-boundary/changes/README.md).

## Proof rules

- Do not add `sorry`, `admit`, or new `axiom` declarations.
- Theorems may depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- Do not use `native_decide`, `@[implemented_by]`, `@[extern]`, or `unsafe`
  in the semantics or the code generator.
- The statements of the main theorems in `lean/SpinelSem/Correct.lean` are frozen.
  Do not weaken a theorem statement to make a proof pass. If you must weaken one,
  explain the change in the pull request and wait for review.
- Do not add dependencies such as Mathlib.

`make check` enforces most of these rules.

## Changes that need discussion first

Open an issue before you change any of these:

- the pinned Lean toolchain (`lean/lean-toolchain`)
- the pinned Spinel version
- CI settings
- a new language feature in the supported Ruby subset

## Spinel bugs

If you find a Spinel bug with spinelean, report it to
[matz/spinel](https://github.com/matz/spinel) with a minimal program that runs
on CRuby and fails on Spinel.
