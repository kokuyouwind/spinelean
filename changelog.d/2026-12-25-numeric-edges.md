### Language and semantics

- Comparing a Float with `<=>` to a value that is not a number returns `nil`, and comparing it to a Rational works.
- `Integer#step` and `Float#step` with arguments that are not numbers raise the same errors as CRuby. `Integer#ceildiv` accepts a Rational.
- `nil.dup`, `nil.to_s(1)`, and calls with a block to a method that String does not have are now in the semantics.

### Fixed

- `Rational#floor`, `ceil`, `round`, and `truncate` now raise `TypeError` for an explicit `nil`, as CRuby does.
