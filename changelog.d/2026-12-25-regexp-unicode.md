### Language and semantics

- Regular expressions with non-ASCII characters, and matching against non-ASCII strings: `/日本(語)?/`, `[ぁ-ん]`, `\u3042`, `[[:alpha:]]`, and `\p{Han}`. Patterns with the `i` option that contain a cased non-ASCII letter, such as `/é/i`, are still out of model.
- More regular expression syntax: nested character classes and `&&`, `(?>…)`, possessive quantifiers, `\R`, `\k<1>`, `(?#…)`, numeric escapes, duplicate group names, and loops over parts that can match the empty string.
- `String#slice!` with a regular expression, `Regexp.new(re)`, `Regexp.new(s, "ix")`, and `==`, `hash`, `to_s`, `freeze`, and `Array()` of `Regexp` and `MatchData` objects.
- Matching a value that is not a String, a Symbol, or `nil` raises `TypeError`; `===` returns `false` for it.
