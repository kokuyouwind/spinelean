### Language and semantics

- `Rational()` and `Complex()` now accept any built-in value, with or without `exception: false`, and raise the same errors as CRuby. More number strings are read, such as `Rational("1/2.5")` and `Complex("1/2+3i")`.

### Fixed

- `Rational("5e ")` no longer raises `ArgumentError` in the semantics. CRuby accepts it, so it now stops as out of the model.
