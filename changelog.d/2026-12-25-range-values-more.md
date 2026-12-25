### Language and semantics

- Ranges with ends that may be nil (`x[a..b]`), copies of ranges (`dup`, `clone`), and ranges inside arrays shown by `inspect` are supported.
- Words such as `methods` in string literals no longer stop a file from being read.

### Fixed

- `puts` of an object with `method_missing` now stops as out of the model instead of printing its `to_s`, because CRuby asks `method_missing` for `to_ary` first.
