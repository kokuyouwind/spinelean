### Fixed

- `Hash#sum` with a block that deletes entries of the same hash no longer adds the deleted entries, in files that also use values such as `Rational`.
- `sum` in files that define `coerce` now matches CRuby when a non-numeric element follows floats, and when a hash or range sum starts from `-0.0`.
