### Language and semantics

- Built-in methods called with a wrong number or type of arguments now raise the same `ArgumentError` or `TypeError`, with the same message, as CRuby. The rules are measured from CRuby 4.0.4 and cover 18 core classes. Some errors that depend on the value of the receiver or of another argument, and calls such as `"a" << 1.5`, where Spinel raises `FrozenError` for the literal, are still outside the semantics.
- `String#scan` with a block that modifies the receiver: a change of length raises `RuntimeError`, and a change that keeps the length continues with the new contents (ASCII strings of up to 14 bytes).
- Case options (`:ascii`, `:turkic`, `:fold`, `:lithuanian`) for `upcase`, `downcase`, `capitalize`, and `swapcase`.
- Backslash escapes in the sets of `tr`, `count`, `delete`, and `squeeze`, and in the replacement of `sub` and `gsub` with a String pattern.
- `Integer#div` and `Integer#remainder` with a Float, and `Integer#ceildiv` and `Integer#remainder` with a Rational.
- `Integer#upto` and `Integer#downto` with a limit that is not an Integer, `Integer#fdiv` of integers above 2**53, `max`, `min`, and `sort` of arrays that mix numbers with `nil` or booleans, `sort` with a block that returns a Float, `zip` with a Range or a Hash, and Float or Rational digits for `round`, `floor`, `ceil`, and `truncate`.
- Fixed values that differed from CRuby: patterns of `any?`, `all?`, and `none?` on Enumerators that yield two values, the encoding of binary Strings read by `Marshal.load`, the product of a large Integer and a Complex, `format("%.1f", n)` for Integers above 2**53, and huge counts of `each_slice` and `each_cons` on receivers without `size`.
