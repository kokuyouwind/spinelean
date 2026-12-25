### Fixed

- `Hash#sum` with a block that deletes entries of the same hash no longer adds the deleted entries, in files that also use values such as `Rational`.
