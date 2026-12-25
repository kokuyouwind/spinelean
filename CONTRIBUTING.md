# Contributing to spinelean

English | [日本語](CONTRIBUTING.ja.md)

Thank you for your interest in spinelean. This page explains how to set up a working copy, what a pull request needs, and the rules that keep the proofs trustworthy.

spinelean is in an experimental stage. The supported Ruby subset, the Lean definitions, and the CLI change often, and breaking changes happen without notice.

## Ways to contribute

- **Report a semantics mismatch.** If `bin/spinelean run FILE.rb` shows that the Lean semantics disagrees with CRuby or Spinel, open an issue with the "Semantics mismatch" template.
- **Report a Spinel difference.** If a program runs on CRuby but fails or prints something else on Spinel, use the "Spinel difference" template. Spinel bugs belong upstream in [matz/spinel](https://github.com/matz/spinel), so the issue here only tracks how spinelean handles it.
- **Add a test program or a proof.** Small Ruby programs in `tests/programs/` and new specifications in `lean/SpinelSem/Specs/` are welcome.
- **Improve the docs.** Many documents under `docs/` are written only in Japanese. English versions exist for the top-level guides (files ending in `.en.md`).

## Set up a working copy

You need:

- Lean 4 through [elan](https://github.com/leanprover/elan). The version is pinned in [`lean/lean-toolchain`](lean/lean-toolchain). There is no Mathlib dependency.
- CRuby 4.0.4 (it bundles Prism, which spinelean uses to read Ruby).
- A [Spinel](https://github.com/matz/spinel) build of commit `3e1072e301` (`spinel --version` prints `2026.11.29+11034`).

```sh
export CRUBY=/path/to/ruby      # CRuby 4.0.4
export SPINEL=/path/to/spinel   # Spinel 3e1072e301
cd lean && lake build && cd ..  # the first build takes a long time
make check-pr                   # must end with "make check-pr: all ok"
```

Run `make check-pr` locally before you open a pull request. It runs the checks that every change needs and the ones that match the files you changed. The full `make check` runs on `main` on a schedule. The GitHub Actions workflow runs part of `make check` on pull requests from forks and on `main`.

## Open a pull request

1. Branch from `main`. Keep one topic per pull request.
2. Run `make check-pr`. It must end with `make check-pr: all ok`. Paste that line into the pull request description. On a branch of this repository, run `make local-ci` after your last commit instead: it runs `make check-pr` and adds a commit that records the result, which the pull request needs before it can be merged.
3. Write one record of your change in `docs/trust-boundary/changes/`. Name it after the decision record in `docs/decisions/` if there is one, or use a date and a short English name. See [`docs/trust-boundary/changes/README.md`](docs/trust-boundary/changes/README.md) (Japanese) for the sections.
4. If you changed which classes, methods, or syntax the semantics supports, regenerate `docs/coverage/features.md` with `make coverage-features`.
5. Fill in the pull request template. Say whether you changed any theorem statement.

Identifiers and commit messages are in English. Documents and comments may be in English or Japanese.

## Proof rules

These rules have no exceptions. `make check` enforces most of them.

- Do not add `sorry`, `admit`, or new `axiom` declarations.
- Theorems may depend only on the axioms `propext`, `Classical.choice`, and `Quot.sound`.
- Do not use `native_decide`. It would add the compiler to the trusted computing base.
- Do not use `@[implemented_by]`, `@[extern]`, or `unsafe` in the semantics or the code generator.
- Do not weaken a theorem statement to make a proof pass. The statements of the main theorems in `lean/SpinelSem/Correct.lean` are frozen.
  - A **weakening** change (adding a precondition, loosening a conclusion, narrowing the scope) needs a "Theorem statement changes" section in the pull request with the old and new statements and the reason. Wait for review.
  - A **generalization or strengthening** keeps the old statement as a corollary. Describe it in the same section.
  - If you are not sure which one it is, treat it as weakening.
- If a proof gets stuck, split it into lemmas and report progress. Do not change the statement to escape.
- Do not add dependencies such as Mathlib.

## Semantics rules

- The evaluator stays executable. Agreement with CRuby and Spinel in differential tests is the evidence that the semantics is right.
- Integer is a parameter of the semantics: CRuby mode (arbitrary precision) and Spinel mode (64-bit, overflow raises). A theorem that says CRuby and Spinel agree states the value range as a precondition.
- Printing an AST back to Ruby is outside the proofs. Its output is always reparsed with Prism and compared with the original AST.
- Reading Ruby into the semantics' AST (Prism, `harness/ast.rb`, `spinel-sem lean-src`) is part of the trusted computing base. Files used as proof targets are registered with `bin/spinelean add FILE.rb Module`, and the generated `lean/SpinelSem/FromRuby/*.lean` files are committed. After you change such a Ruby file, run `make ruby-lean-update` and `bin/spinelean specs --update`.
- Lifting never rewrites code into a "similar" shape. For example, `a > b` is not read as `b < a`, because that changes the evaluation order. A shape the internal representation lacks becomes `none`.
- When the semantics does not define a behavior, it stops and reports it as out of model. It never approximates.

## Differential testing rules

- Compare stdout, the exit status, and the exception class (with the message normalized).
- Shrink every mismatch and classify it as a Spinel bug, an intentional difference documented in Spinel's README, CRuby-specific behavior, or a semantics error.
- Run generated programs only inside the working copy.

## Layout rules that avoid merge conflicts

Several changes are often developed at the same time. `make check` (`layout-check`) enforces these rules.

- Write a new file for each change record instead of appending to a shared file. The closed records in `docs/trust-boundary/` (`lemmas.md`, `statement-history.md`, `semantics.md`, `ast-history.md`, `source-rewrite.md`) never change.
- Insert entries into lists (the imports in `lean/SpinelSem.lean`, `harness/targets.txt`, the check groups in the `Makefile`, the `require_relative` lines in `harness/source_rewrite.rb`) in name order, not at the end.
- Write user-visible changes in a new file in [`changelog.d/`](changelog.d/README.md), not in `CHANGELOG.md`.
- Do not commit `docs/coverage/spinel.md` or `docs/coverage/bootstrap.md` together with other changes. Write the new counts in the pull request description. The two tables are recounted on `main` in a pull request of their own.
- In the `Makefile`, write one `.PHONY` target per line, and one prerequisite per line for `check-diff`, `check-static`, and `check-multi`.
- Give every `lean/SpinelSem/*.lean` file a `/-! # Title -/` header that says what it is for.
- Do not link to pages that readers cannot open, such as private claude.ai pages.

## Changes that need discussion first

Open an issue before you change any of these:

- the pinned Lean toolchain (`lean/lean-toolchain`)
- the pinned Spinel version
- CI settings (`.github/workflows/`)
- a new dependency

## Spinel bugs

spinelean does not change Spinel's source and always tests against a pinned release.
Report a Spinel bug to [matz/spinel](https://github.com/matz/spinel) yourself, with the smallest program that runs on CRuby and fails on Spinel.
Tools in this repository never open issues or pull requests on Spinel automatically.
When you copy a test from Spinel into `tests/programs/`, record the source file and commit (Spinel is MIT-licensed).

## License

By contributing, you agree that your contributions are released under the [MIT License](LICENSE).
