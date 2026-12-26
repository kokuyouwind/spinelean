### Language and semantics

- `max`, `min`, and `sort` of arrays that mix numbers, Strings, Symbols, `nil`, and other values, with the ArgumentError that CRuby raises. `sort` covers arrays of up to two such elements.
- Regexp and MatchData as Hash keys, and `eql?` on arrays and hashes that hold objects, Ranges, or Regexps.
- `Hash#sum`, `Hash#max` and `Hash#min` with a block, `Hash#flatten` with a depth, `Comparable#clamp` with a Range, and the exceptions of `Array#transpose`.
- `[*r]` and `Array(r)` of a String Range, `h.default = "x"`, and `new` with arguments on a variable that holds `Array`, `Hash`, or `String`.
