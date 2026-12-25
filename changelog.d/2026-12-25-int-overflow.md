### Language and semantics

- Integer results outside the 64-bit range now follow each implementation: a variable that Spinel gives a Bignum type because it grows in a `while` loop keeps its exact value, and other results raise `RangeError` in Spinel mode, which `rescue` and `ensure` can handle.
- `Rational` values with a numerator or denominator outside the 64-bit range are read, and so is `Integer(rational)`. Powers with an exponent that is too large raise `ArgumentError`, as in CRuby.

### Fixes

- `Array(x)` kept no output or state from `to_a` when it returned `nil`. The semantics now keeps both.
- When a comparison in `sort` leaves the semantics, the output no longer includes what the comparisons printed.
