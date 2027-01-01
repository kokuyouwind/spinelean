### Language and semantics

- Regular expressions with the `i` option and non-ASCII letters, such as `/é/i`, `/ß/i`, and `/(ä)\1/i`.
- Script, general category, and emoji properties, such as `\p{Greek}`, `\p{Lu}`, and `\p{Emoji}`.
- More regular expression syntax: conditions `(?(1)a|b)`, group calls `\g<name>` without recursion, `\K`, `\G`, lookbehind with branches of different lengths, relative backreferences, and bounded loops over parts that can match the empty string. `=~` with a pattern whose `\K` moves the start of the match is still outside the semantics.
- `Regexp.new(s)` and `/#{s}/` raise `RegexpError` with the message of CRuby when the pattern is not valid.
