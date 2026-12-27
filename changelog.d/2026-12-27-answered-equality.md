### Fixed

- `[1] == x`, `"a" == x`, and `{} == x` gave a wrong result when the class of `x` defines `==` and answers `to_ary`, `to_str`, or `to_hash` through `respond_to?` or `respond_to_missing?`. Such files are now rejected.
