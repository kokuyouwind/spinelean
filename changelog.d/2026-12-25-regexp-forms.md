### Language and semantics

- `$+`, assignment to `$~`, `Regexp.last_match` with a computed group, `Regexp.try_convert`, the `o` option on an interpolated regular expression, `is_a?(Regexp)`, `is_a?(MatchData)`, and `RegexpError` can now be read.
- Methods that read `$~` or `$1` can now also call `str.slice!(re, group)`, `str.byteindex(re, offset)`, `str.byterindex(re, offset)`, and `str[re] = value`.

### Fixed

- `Regexp.union` now raises `TypeError` for a Symbol among several operands, as CRuby does, and returns a single Regexp operand unchanged.
