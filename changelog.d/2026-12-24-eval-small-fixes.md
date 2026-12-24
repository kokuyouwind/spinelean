### Language and semantics

- `Hash#delete` with a block is now supported.

### Fixes

- `min` and `max` on an array held in a variable now call a user-defined `<=>` with the same receiver and argument as CRuby, and `minmax` computes the maximum first.
- `(...2.5).minmax` now raises the same exception as in CRuby.
