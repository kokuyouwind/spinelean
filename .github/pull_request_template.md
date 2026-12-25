<!-- English or Japanese is fine. / 英語でも日本語でもかまいません。 -->

## Why

<!-- What problem does this solve? Link the issue if there is one. -->

## What changed

<!-- The main changes. Mention new or changed theorems, semantics, and harness checks. -->

## Theorem statement changes

<!--
Did you change any theorem statement (frozen statements in lean/SpinelSem/Correct.lean or existing lemmas)?
- No: write "None".
- Weakening (added precondition, looser conclusion, narrower scope): show the old and new statements and the reason. This needs review before merge.
- Generalization or strengthening: show the old and new statements and say how the old statement follows as a corollary.
-->

None.

## Checklist

- [ ] `make check-pr` passes. Summary line: `make check-pr: all ok`
- [ ] No `sorry`, `admit`, new `axiom`, or `native_decide`
- [ ] A change record is in `docs/trust-boundary/changes/` (if the proofs, semantics, or trusted computing base changed)
- [ ] `docs/coverage/features.md` is regenerated with `make coverage-features` (if supported classes, methods, or syntax changed)
- [ ] Generated files are up to date (`make ruby-lean-update`, `bin/spinelean specs --update`) (if a proof-target Ruby file changed)
