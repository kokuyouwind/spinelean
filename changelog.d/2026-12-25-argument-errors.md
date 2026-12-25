### Language and semantics

- Built-in methods called with a wrong number or type of arguments now raise the same `ArgumentError` or `TypeError`, with the same message, as CRuby. The rules are measured from CRuby 4.0.4 and cover 18 core classes.
- `String#scan` with a block that modifies the receiver: a change of length raises `RuntimeError`, and a change that keeps the length continues with the new contents (ASCII strings of up to 14 bytes).
- Case options (`:ascii`, `:turkic`, `:fold`, `:lithuanian`) for `upcase`, `downcase`, `capitalize`, and `swapcase`.
- Backslash escapes in the sets of `tr`, `count`, `delete`, and `squeeze`, and in the replacement of `sub` and `gsub` with a String pattern.
- `Integer#div` and `Integer#remainder` with a Float, and `Integer#ceildiv` and `Integer#remainder` with a Rational.
