### Language and semantics

- Programs that contain an integer literal outside 64 bits and `rescue`, when no `rescue` catches an integer overflow. The combination with `ensure` stays outside the semantics.
- `MatchData#[]` with a Range, a start and length, or a Float, `MatchData#values_at` with any number of arguments, and `MatchData#deconstruct_keys`.
- `Hash#default_proc=`.
- Known issue: `xs[i]` and `s[i]` with an index outside 64 bits give `nil` in the semantics. CRuby and Spinel raise RangeError.
- Fixed `deconstruct_keys` and `deconstruct` that an included module defines for a Struct or Data, and `Rational()` of a String that contains a null character.
